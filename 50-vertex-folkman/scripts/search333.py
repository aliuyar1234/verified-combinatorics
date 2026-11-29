"""Puncture HoG 54024, break edges, saturate, test under CaDiCaL."""

import argparse
import itertools
import random
import subprocess
from pathlib import Path


def solve(rows, solver):
    n = len(rows)
    clauses = [tuple(3 * v + c + 1 for c in range(3)) for v in range(n)]
    triangles = [
        (u, v, w)
        for u, v in itertools.combinations(range(n), 2)
        if rows[u] >> v & 1
        for w in range(v + 1, n)
        if rows[u] & rows[v] & (1 << w)
    ]
    for u, v, w in triangles:
        for c in range(3):
            clauses.append(tuple(-3 * i - c - 1 for i in (u, v, w)))
    a, b, _ = triangles[0]
    clauses.extend([(3 * a + 1,), (-3 * b - 3,)])
    cnf = f"p cnf {3 * n} {len(clauses)}\n" + "".join(
        " ".join(map(str, cl)) + " 0\n" for cl in clauses
    )
    result = subprocess.run([solver, "-q"], input=cnf, text=True, capture_output=True)
    if result.returncode == 20:
        return None
    if result.returncode != 10:
        raise RuntimeError(result.stderr)
    positives = {
        int(x)
        for l in result.stdout.splitlines()
        if l.startswith("v ")
        for x in l[2:].split()
        if int(x) > 0
    }
    colors = [next(c for c in range(3) if 3 * v + c + 1 in positives) for v in range(n)]
    assert all(len({colors[i] for i in t}) > 1 for t in triangles)
    return colors


def trial(rows, vertex, deletions, rng, solver):
    rows = [
        r % (1 << vertex) | (r >> (vertex + 1) << vertex)
        for i, r in enumerate(rows)
        if i != vertex
    ]
    pairs = list(itertools.combinations(range(len(rows)), 2))
    for a, b in rng.sample([(a, b) for a, b in pairs if rows[a] >> b & 1], deletions):
        rows[a] ^= 1 << b
        rows[b] ^= 1 << a
    colors = solve(rows, solver)
    if colors is not None:
        rng.shuffle(pairs)
        pairs.sort(key=lambda e: colors[e[0]] != colors[e[1]])
        for a, b in pairs:
            if rows[a] >> b & 1:
                continue
            common = rows[a] & rows[b]
            if any(common & rows[v] for v in range(len(rows)) if common >> v & 1):
                continue
            rows[a] |= 1 << b
            rows[b] |= 1 << a
        colors = solve(rows, solver)
    return rows if colors is None else None


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("solver")
    p.add_argument("rounds", type=int)
    p.add_argument("seed", type=int)
    args = p.parse_args()
    rng = random.Random(args.seed)
    rows = list(map(int, Path("data/graph51.txt").read_text().split()))
    for i in range(args.rounds):
        result = trial(
            rows, i % 51, 0 if i < 51 else rng.randrange(1, 30), rng, args.solver
        )
        if result is not None:
            print("arrow", len(result), result, flush=True)
            break
    else:
        print("completed", args.rounds, "puncture and saturation trials")
