"""Refine a checked fiber tree at a smaller goal, retaining its existing splits."""

import argparse
import json
from pathlib import Path
import numpy as np

from fiber_check import check, read_certificate
from fiber_cover import Problem
from price import Pricer


def refine(
    source,
    goal,
    output,
    limit,
    bank,
    symmetry,
    price=True,
    strong=False,
    trace_cuts=False,
    large=False,
    propagate=False,
    meet=False,
):
    old = read_certificate(source)
    if any(row[0] > 2 for row in old["features"]):
        raise ValueError("Expected a flat-fiber certificate")
    root = old["root"]
    limits = {}
    check(old, leaf_limits=limits)
    print(
        "leaves requiring refinement",
        sum(k > goal for k in limits.values()),
        "of",
        len(limits),
        flush=True,
    )
    p = Problem(root, bank, symmetry=symmetry or old.get("symmetry", False))
    extra = [w for w in old["weights"] if tuple(w) not in p.known]
    if extra:
        p.base = np.vstack([p.base, extra])
        p.known.update(map(tuple, extra))
        p.base_cost = p.base.sum(axis=1)
    p.pricer = Pricer(root, large=large) if price or large else None
    if meet:
        from meeting import Meetings

        p.meetings = Meetings(root, p.payment, p.cap)
    p.goal = goal
    p.strong = strong
    p.trace_cuts = trace_cuts
    p.row_limit = len(p.base) + 3000
    from fiber_check import Geometry

    g = Geometry(root)
    fs = [
        p.unit[args[1]] if args[0] == 2 else p.index[tuple(g.feature(*args)[0])]
        for args in old["features"]
    ]
    row_ids = {tuple(w): j for j, w in enumerate(p.base)}
    old_ids = [row_ids[tuple(w)] for w in old["weights"]]
    leaves = 0

    from fiber_intervals import Intervals

    interval = Intervals(p.features, p.unit, p.sym)

    def replay(node, L, H, active):

        nonlocal leaves
        if node[0] == "tighten":
            return ["tighten", replay(node[1], L, H, True)]
        before = L, H
        if active:
            if old["features"] != p.labels or bool(old.get("symmetry")) != bool(
                len(p.sym)
            ):
                raise ValueError(
                    "Propagated source boxes require the same feature ordering and symmetries"
                )
            L, H = L.copy(), H.copy()
            if not interval.tighten(L, H):
                return ["empty"]
        if node[0] == "split":
            _, i, cut, a, b = node
            i = fs[i]
            low, high = L.copy(), H.copy()
            low[i], high[i] = cut + 1, cut
            return [
                "split",
                i,
                cut,
                replay(a, L, high, active),
                replay(b, low, H, active),
            ]
        if node[0] == "solve":
            return node
        if limits[id(node)] <= goal:

            def translate(tag):
                if tag[0] == "w":
                    return ["w", old_ids[tag[1]]]
                if tag[0] in ("lo", "hi"):
                    return [tag[0], fs[tag[1]]]
                return tag

            return [node[0], [[k, translate(tag)] for k, tag in node[1]]]
        leaves += 1
        if leaves % 40 == 1:
            print("old leaf", leaves, "new nodes", p.nodes, flush=True)
        p.interval = interval if active or propagate else None
        result = p.visit(*before, goal, limit)
        return ["tighten", result] if propagate and not active else result

    tree = replay(
        old["tree"],
        np.zeros(len(p.high), dtype=int),
        p.high,
        bool(old.get("propagate")),
    )
    ids = {}

    def prune(t):
        if t[0] == "split":
            prune(t[3])
            prune(t[4])
        elif t[0] == "tighten":
            prune(t[1])
        elif t[0] not in ("solve", "empty"):
            for _, tag in t[1]:
                if tag[0] == "w":
                    tag[1] = ids.setdefault(tag[1], len(ids))

    prune(tree)
    cert = dict(
        root=root,
        goal=goal,
        tree=tree,
        features=p.labels,
        symmetry=bool(len(p.sym)),
        propagate=bool(old.get("propagate")),
        weights=p.base[list(ids)].astype(int).tolist(),
    )
    print("checked", check(cert), flush=True)
    Path(output).write_text(json.dumps(cert, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("source")
    parser.add_argument("goal", type=int)
    parser.add_argument("bank")
    parser.add_argument("output")
    parser.add_argument("--limit", type=int, default=5000)
    parser.add_argument("--symmetry", action="store_true")
    parser.add_argument("--no-price", action="store_true")
    parser.add_argument("--strong", action="store_true")
    parser.add_argument("--trace-cuts", action="store_true")
    parser.add_argument("--large", action="store_true")
    parser.add_argument(
        "--propagate",
        action="store_true",
        help="Tighten integer intervals in newly searched boxes",
    )
    parser.add_argument("--meet", action="store_true")
    args = parser.parse_args()
    refine(
        args.source,
        args.goal,
        args.output,
        args.limit,
        args.bank,
        args.symmetry,
        not args.no_price,
        args.strong,
        args.trace_cuts,
        args.large,
        args.propagate,
        args.meet,
    )
