"""Compute one cover for each orbit under factor symmetries and square transposition."""

import argparse
import contextlib
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations_with_replacement, permutations, product
from pathlib import Path

from core_cover import solve
from hunt_graphs import EDGES
from check_cover import check


def factor_orbits(edges):
    E = {frozenset((a - 1, b - 1)) for a, b in edges}
    group = [
        p
        for p in permutations(range(8))
        if all(frozenset((p[a], p[b])) in E for a, b in E)
    ]
    return sorted({min(p[i] for p in group) for i in range(8)})


def run(job):
    a, b, r, dest, rounds, star = job
    file = dest / f"{a}x{b}-r{r}.json"
    with open("/dev/null", "w") as log, contextlib.redirect_stdout(log):
        solve(r, rounds, dest=file, factors=(a, b), star=star)
    return a, b, *check(file)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("directory", type=Path)
    p.add_argument("--rounds", type=int, default=25)
    p.add_argument("--workers", type=int, default=2)
    p.add_argument("--star", action="store_true")
    args = p.parse_args()
    args.directory.mkdir(exist_ok=True, parents=True)
    reps = list(map(factor_orbits, EDGES))
    jobs = []
    for a, b in combinations_with_replacement(range(3), 2):
        for i, j in product(reps[a], reps[b]):
            if a == b and i > j:
                continue
            jobs.append(
                (a + 1, b + 1, 8 * i + j, args.directory, args.rounds, args.star)
            )
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        for result in pool.map(run, jobs):
            print(*result, flush=True)
