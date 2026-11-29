"""Refine independent leaves in parallel and export the strongest complete proof obtained."""

import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import partial
import gzip
import hashlib
import json
import os
from pathlib import Path

import numpy as np

from fiber_check import Geometry, check, check_subtree, read_certificate
from fiber_cover import Problem
from fiber_intervals import Intervals
from fiber_symmetry import inequalities
from price import Pricer


def save(path, data):
    temp = path.with_name(f"{path.name}.{os.getpid()}.tmp")
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(temp, "wt") as stream:
        json.dump(data, stream, separators=(",", ":"))
        stream.write("\n")
    temp.replace(path)


def map_weights(tree, index):
    if tree[0] == "split":
        map_weights(tree[3], index)
        map_weights(tree[4], index)
    elif tree[0] == "tighten":
        map_weights(tree[1], index)
    elif tree[0] not in ("empty", "solve"):
        for _, tag in tree[1]:
            if tag[0] == "w":
                tag[1] = index(tag[1])


def obligations(data, goal):
    geom = Geometry(data["root"])
    limits = {}
    check(data, leaf_limits=limits)
    features = [geom.feature(*args) for args in data["features"]]
    units = {v: i for i, (t, v, _) in enumerate(data["features"]) if t == 2}
    engine = Intervals(
        [w for w, _ in features],
        [units[i] for i in range(64)],
        inequalities(data["root"]) if data.get("symmetry") else [],
    )
    tasks = []
    leaves = {}

    def walk(t, lo, hi, active):
        if t[0] == "tighten":
            walk(t[1], lo, hi, True)
            return
        if t[0] != "split":
            i = len(leaves)
            leaves[id(t)] = i
            if id(t) in limits and limits[id(t)] > goal:
                tasks.append((i, lo, hi, active))
            return
        if active:
            lo, hi = lo.copy(), hi.copy()
            assert engine.tighten(lo, hi)
        _, j, cut, left, right = t
        top, bottom = hi.copy(), lo.copy()
        top[j], bottom[j] = cut, cut + 1
        walk(left, lo, top, active)
        walk(right, bottom, hi, active)

    walk(
        data["tree"],
        [0] * len(features),
        [h for _, h in features],
        bool(data.get("propagate")),
    )
    return leaves, tasks


def worker_setup(source, bank, goal, large, meet):
    global problem, engine
    data = read_certificate(source)
    problem = Problem(
        data["root"], bank, symmetry=data.get("symmetry", False), propagate=True
    )
    if data["features"] != problem.labels:
        raise ValueError(
            "This refiner requires the standard flat-fiber feature ordering"
        )
    engine = problem.interval
    if meet:
        from meeting import Meetings

        problem.meetings = Meetings(problem.r, problem.payment, problem.cap)
    extra = [row for row in data["weights"] if tuple(row) not in problem.known]
    if extra:
        problem.base = np.vstack([problem.base, extra])
        problem.known.update(map(tuple, extra))
        problem.base_cost = problem.base.sum(1)
    problem.goal = goal
    problem.pricer = Pricer(data["root"], large=large)
    problem.row_limit = len(problem.base) + 4000


def refine_one(job, *, directory, cap, propagate):
    i, lo, hi, active = job
    path = directory / f"{i}.json.gz"
    if path.exists():
        return True
    problem.interval = engine if propagate or active else None
    problem.nodes = 0
    try:
        tree = problem.visit(np.array(lo), np.array(hi), problem.goal, cap)
    except RuntimeError as exc:
        if str(exc) != "limit":
            raise
        return False
    used = {}
    map_weights(tree, lambda j: used.setdefault(j, len(used)))
    if propagate and not active:
        tree = ["tighten", tree]
    part = {"tree": tree, "weights": problem.base[list(used)].astype(int).tolist()}
    check_subtree(
        dict(
            part,
            root=problem.r,
            goal=problem.goal,
            features=problem.labels,
            symmetry=bool(len(problem.sym)),
            propagate=active,
        ),
        lo,
        hi,
    )
    save(path, part)
    return True


def assemble(data, leaves, tasks, get, goal):
    required = {j for j, *_ in tasks}
    weights = list(map(tuple, data["weights"]))
    indices = {w: j for j, w in enumerate(weights)}

    def replace(t):
        if t[0] == "split":
            return [*t[:3], replace(t[3]), replace(t[4])]
        if t[0] == "tighten":
            return ["tighten", replace(t[1])]
        i = leaves[id(t)]
        part = get(i) if i in required else None
        if part is None:
            return t
        remap = []
        for w in map(tuple, part["weights"]):
            if w not in indices:
                indices[w] = len(weights)
                weights.append(w)
            remap.append(indices[w])
        map_weights(part["tree"], remap.__getitem__)
        return part["tree"]

    tree = replace(data["tree"])
    result = dict(data, weights=list(map(list, weights)), tree=tree)
    limits = {}
    check(result, leaf_limits=limits)
    result["goal"] = max(1, max(limits.values(), default=1))
    print(
        "verified upper",
        result["goal"],
        "leaves above requested goal",
        sum(x > goal for x in limits.values()),
        flush=True,
    )
    return result


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source", type=Path)
    cli.add_argument("goal", type=int)
    cli.add_argument("bank", type=Path)
    cli.add_argument("output", type=Path)
    cli.add_argument("checkpoint", type=Path)
    cli.add_argument("--workers", type=int, default=2)
    cli.add_argument(
        "--limit", type=int, default=200, help="Search nodes per unfinished leaf"
    )
    cli.add_argument("--propagate", action="store_true")
    cli.add_argument("--large", action="store_true")
    cli.add_argument("--meet", action="store_true", help="Allow product-site meetings")
    args = cli.parse_args()
    data = read_certificate(args.source)
    if any(tag[0] > 2 for tag in data["features"]):
        cli.error("expected a flat-fiber source")
    if not 0 < args.goal <= data["goal"] or args.workers < 1 or args.limit < 1:
        cli.error(
            "expected a positive target at most the source bound and positive search limits"
        )
    leaves, tasks = obligations(data, args.goal)
    digest = hashlib.sha256(args.source.read_bytes()).hexdigest()[:24]
    directory = args.checkpoint / f"{digest}-{args.goal}"
    directory.mkdir(exist_ok=True, parents=True)
    job = partial(
        refine_one, directory=directory, cap=args.limit, propagate=args.propagate
    )
    with ProcessPoolExecutor(
        args.workers,
        initializer=worker_setup,
        initargs=(args.source, args.bank, args.goal, args.large, args.meet),
    ) as pool:
        solved = sum(pool.map(job, tasks))
    print("refined", solved, "of", len(tasks), flush=True)

    def get(i):
        path = directory / f"{i}.json.gz"
        return read_certificate(path) if path.exists() else None

    save(args.output, assemble(data, leaves, tasks, get, args.goal))


if __name__ == "__main__":
    main()
