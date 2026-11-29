"""Emit a no-rainbow formula on arbitrary endpoints, using AB at n-1."""

import argparse
from itertools import combinations, product
from pathlib import Path

from sat_kernel import shore_equalities


def frame(n, second_swaps):
    m = n + 1
    variables, shore = shore_equalities(n, m)
    half = len(variables)

    def shift(lit):
        return half + lit if lit > 0 else lit - half

    def eq(side, a, i, b, j):
        if a > b:
            a, b, i, j = b, a, j, i
        v = variables[a, b, i, j]
        return v if side == 0 else shift(v)

    clauses = shore + [[shift(x) for x in clause] for clause in shore]
    pairs = list(combinations(range(n), 2))
    for selection in product(range(m), repeat=n):
        left = [variables[a, b, selection[a], selection[b]] for a, b in pairs]
        clauses.append(left + [shift(x) for x in left])
    # Fix the rainbow edge in each of colours 1,...,n-1 at slot 0.
    for a, b in combinations(range(1, n), 2):
        clauses.extend(([-variables[a, b, 0, 0]], [-shift(variables[a, b, 0, 0])]))
    # A missing colour has at least two edges free on each shore. A doubly
    # free edge extends the rainbow. Thus the two pairs of free edges are
    # disjoint, and the two left-free edges hit distinct right anchors.
    for c in range(1, n):
        for i in (0, 1):
            clauses.append([-variables[0, c, i, 0]])
        for i in (2, 3):
            clauses.append([-shift(variables[0, c, i, 0])])
    clauses.extend(([shift(variables[0, 1, 0, 0])], [shift(variables[0, 2, 1, 0])]))
    for i in (2, 3):
        clauses.append([variables[0, c, i, 0] for c in range(1, n)])
    for c in range(1, n):
        # Plain nonframe slots are ordered by earliest previous left
        # occurrence, or placed last if the vertex has not appeared yet.
        first = 4 if second_swaps and c in (1, 2) else 1
        for i in range(first + 1, m):
            for a in range(c):
                for k in range(m):
                    earlier = [
                        variables[b, c, t, i - 1]
                        for b in range(a + 1)
                        for t in range(k if b == a else m)
                    ]
                    clauses.append([-variables[a, c, k, i]] + earlier)
    # Order the two right-free edges according to the colours they hit.
    for a in range(1, n):
        for b in range(1, a + 1):
            clauses.append([-variables[0, a, 2, 0], -variables[0, b, 3, 0]])
    if second_swaps:
        for c in (1, 2):
            # Exchange colour c's anchor with the colour-0 edge that meets
            # it only on the right. The old anchor is now left-free. Pick
            # one more left-free edge and two right-free edges of colour c.
            selected = [(0, c - 1)] + [(b, 0) for b in range(1, n) if b != c]
            for i, side in ((1, 0), (2, 1), (3, 1)):
                clauses.extend([[-eq(side, c, i, b, j)] for b, j in selected])
                clauses.append([eq(1 - side, c, i, b, j) for b, j in selected])
            for u, (a, k) in enumerate(selected):
                for b, j in selected[: u + 1]:
                    clauses.append([-eq(0, c, 2, a, k), -eq(0, c, 3, b, j)])
    return half * 2, clauses


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("n", type=int)
    ap.add_argument("cnf", type=Path)
    ap.add_argument("--second-swaps", action="store_true")
    args = ap.parse_args()
    if args.n < 3:
        ap.error("at least three colours required")
    count, clauses = frame(args.n, args.second_swaps)
    with args.cnf.open("w") as out:
        print("p cnf", count, len(clauses), file=out)
        for c in clauses:
            print(*c, 0, file=out)


if __name__ == "__main__":
    main()
