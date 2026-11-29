"""Exactly search arbitrary neighborhoods of one new vertex on each punctured core."""

import itertools
import sys
from pathlib import Path
from pysat.solvers import Cadical195


def extend(rows):
    n = len(rows)
    edges = [(u, v) for u, v in itertools.combinations(range(n), 2) if rows[u] >> v & 1]
    triangles = [
        (u, v, w)
        for u, v in edges
        for w in range(v + 1, n)
        if rows[u] & rows[v] & (1 << w)
    ]
    choose = lambda v: v + 1
    both = lambda e: n + e + 1
    lit = lambda v, c: 3 * v + c + 1
    active = lambda e: 3 * n + e + 1
    with Cadical195() as neighborhoods, Cadical195() as partitions:
        for t in triangles:
            neighborhoods.add_clause([-choose(v) for v in t])
            for c in range(3):
                partitions.add_clause([-lit(v, c) for v in t])
        for v in range(n):
            partitions.add_clause([lit(v, c) for c in range(3)])
        partitions.add_clause([-lit(0, 2)])
        for e, (u, v) in enumerate(edges):
            for w in (u, v):
                neighborhoods.add_clause([-both(e), choose(w)])
            # Permute colors so the new vertex is red.
            partitions.add_clause([-active(e), -lit(u, 0), -lit(v, 0)])
        rounds = 0
        while neighborhoods.solve():
            truth = set(neighborhoods.get_model())
            s = sum(1 << v for v in range(n) if choose(v) in truth)
            enabled = [
                active(e) for e, (u, v) in enumerate(edges) if s >> u & s >> v & 1
            ]
            if not partitions.solve(assumptions=enabled):
                return rounds, s
            truth = set(partitions.get_model())
            colors = [next(c for c in range(3) if lit(v, c) in truth) for v in range(n)]
            assert all(len({colors[v] for v in t}) > 1 for t in triangles)
            for c in range(3):
                neighborhoods.add_clause(
                    [
                        both(e)
                        for e, (u, v) in enumerate(edges)
                        if colors[u] == colors[v] == c
                    ]
                )
            rounds += 1
        return rounds, None


def orbit(u, v):
    return min(
        tuple(sorted((x // 17 * 17 + (x + r) % 17 for x in (u, v)))) for r in range(17)
    )


if __name__ == "__main__":
    data = list(map(int, Path("data/graph51.txt").read_text().split()))
    rot = lambda v: v // 17 * 17 + (v + 1) % 17
    assert all(
        (data[i] >> j & 1) == (data[rot(i)] >> rot(j) & 1)
        for i, j in itertools.product(range(51), repeat=2)
    )
    reps = sorted({orbit(u, v) for u, v in itertools.combinations(range(51), 2)})
    offset, step = map(int, sys.argv[1:])
    for u, v in reps[offset::step]:
        vs = [w for w in range(51) if w not in (u, v)]
        rows = [sum((data[i] >> j & 1) << k for k, j in enumerate(vs)) for i in vs]
        count, s = extend(rows)
        print(u, v, count, "exhausted" if s is None else f"witness {s}", flush=True)
        if s is not None:
            break
