"""SAT relaxation of all extensions of projected seeds, with exact witness checking."""

import argparse
from itertools import combinations, product
from pysat.solvers import Cadical195
from hunt import cover
from projection_seeds import seeds


def disjoint(a, b):
    return all(x != y for x, y in zip(a, b))


def trace_search(seed, limit, conflicts):
    r = len(seed[0])
    k, t = (2, 5) if r == 4 else (1, 3)
    fresh = tuple(1 + max(a[p] for a in seed) for p in range(r))
    rows = []
    residual = []
    for x in product(*(range(n + 1) for n in fresh)):
        missed = [j for j, a in enumerate(seed) if disjoint(x, a)]
        if (k == 1 and missed) or any(
            disjoint(seed[left], seed[right]) for left, right in combinations(missed, 2)
        ):
            continue
        rows.append(x)
        residual.append(sum(1 << j for j in missed))
    with Cadical195() as s:
        for a in seed:
            s.add_clause([rows.index(a) + 1])
        for a, b in combinations(range(len(rows)), 2):
            if (k == 1 or residual[a] & residual[b]) and disjoint(rows[a], rows[b]):
                s.add_clause([-a - 1, -b - 1])
        for step in range(limit):
            s.conf_budget(conflicts)
            sat = s.solve_limited()
            if sat is None:
                return "conflict-limit", step
            if not sat:
                return "closed", step
            picked = [v - 1 for v in s.get_model() if 0 < v <= len(rows)]
            if k == 2:
                cuts = 0
                for i, a in enumerate(picked):
                    neighbors = [
                        b for b in picked[i + 1 :] if disjoint(rows[a], rows[b])
                    ]
                    for b, c in combinations(neighbors, 2):
                        if disjoint(rows[b], rows[c]):
                            s.add_clause([-a - 1, -b - 1, -c - 1])
                            cuts += 1
                if cuts:
                    continue
            family = [rows[a] for a in picked]
            # Give each occurrence of an unknown label a private value. A cover
            # of this split family can replace a private vertex by any old
            # vertex of its sole row, when such an old vertex exists.
            split = [
                tuple(x if x < fresh[p] else fresh[p] + j for p, x in enumerate(a))
                for j, a in enumerate(family)
            ]
            query = cover(split, t)
            if query is None:
                if cover(family, t) is None:
                    return "counterexample", family
                return "open-trace-model", step
            old = set()
            for j, p in query:
                if family[j][p] == fresh[p]:
                    p = next((i for i in range(r) if family[j][i] < fresh[i]), None)
                    if p is None:
                        return "open-trace-model", step
                old.add((p, family[j][p]))
            s.add_clause(
                [a + 1 for a, x in enumerate(rows) if all(x[p] != v for p, v in old)]
            )
        return "iteration-limit", limit


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("rank", type=int, choices=(4, 5))
    ap.add_argument("--iterations", type=int, default=2000)
    ap.add_argument("--conflicts", type=int, default=5000)
    args = ap.parse_args()
    for j, seed in enumerate(seeds(args.rank), 1):
        print(j, *trace_search(seed, args.iterations, args.conflicts), flush=True)
