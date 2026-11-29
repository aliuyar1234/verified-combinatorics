"""Incremental equality-partition SAT search for finite Ryser counterexamples."""

import argparse
import itertools
import json
from functools import lru_cache
from pysat.solvers import Cadical195
from pysat.card import CardEnc


def plane(rank):
    q = rank - 1

    def value(slope, x, y):
        if q == 3:
            return (y + slope * x) % 3
        # GF(4) in the polynomial basis modulo X^2 + X + 1
        prod = (x if slope & 1 else 0) ^ (x << 1 if slope & 2 else 0)
        return y ^ (prod ^ (7 if prod & 4 else 0))

    return [
        (x, *(value(s, x, y) for s in range(q))) for x in range(q) for y in range(q)
    ]


def seed(rank, copies, trim):
    q = rank - 1
    return [
        tuple(c * q + v for v in row)
        for c in range(copies)
        for row in plane(rank)[: q * q - trim]
    ]


def mixed_core():
    """Order-three instance of Bishnoi and Pepe's two-plane construction."""
    first = [r for r in plane(4) if r[0] != 0 or r == (0, 0, 0, 0)]
    second = [
        ((0, 3, 4)[x], y + 3, z + 3, w + 3)
        for x, y, z, w in plane(4)
        if y == 0 or z == 0 or w == 1
    ]
    return first + second + [(3, 0, 0, 0), (5, 3, 3, 4)]


def cover(rows, budget):
    masks = {}
    for a, row in enumerate(rows):
        for p, v in enumerate(row):
            masks[p, v] = masks.get((p, v), 0) | (1 << a)

    @lru_cache(None)
    def visit(rest, t):
        if not rest:
            return ()
        if not t:
            return None
        a = (rest & -rest).bit_length() - 1
        options = sorted(
            enumerate(rows[a]), key=lambda pv: -(rest & masks[pv]).bit_count()
        )
        for p, v in options:
            child = visit(rest & ~masks[p, v], t - 1)
            if child is not None:
                return ((a, p), *child)
        return None

    return visit((1 << len(rows)) - 1, budget)


def run(
    rank,
    n,
    copies,
    trim,
    iterations,
    conflicts,
    obstruction=False,
    all_projections=False,
    mixed=False,
    nested=None,
    cycle=False,
    proj5=False,
    *,
    fixed_rows=None,
    configure=None,
):
    nu = 2 if rank == 5 else 3
    t = (rank - 1) * nu
    if obstruction:
        assert rank == 4
        nu, t = 2, 5
    fixed = seed(rank, copies, trim) if fixed_rows is None else fixed_rows
    if proj5:
        if rank != 5 or copies or obstruction or mixed:
            raise ValueError("proj5 requires rank five without another seed")
        nu, t = 1, 3
    if nested is not None:
        from itertools import islice
        from projection_seeds import seeds

        if not obstruction or nested < 1 or n < 11 or copies or mixed:
            raise ValueError(
                "nested requires an obstruction search of at least 11 rows"
            )
        fixed = next(islice(seeds(4), nested - 1, None), None)
        if fixed is None:
            raise ValueError("canonical seed index is out of range")
    if cycle and nested is None:
        raise ValueError("cycle requires a nested seed")
    projection = 7 if obstruction else (5 if proj5 else t + 1)
    if mixed:
        assert rank == 4
        fixed = mixed_core() + [tuple(v + 6 for v in row) for row in fixed]
    if len(fixed) > n:
        raise ValueError("more seed rows than available rows")
    pairs = list(itertools.combinations(range(n), 2))
    literals = {
        (a, b, p): 1 + i * rank + p
        for i, (a, b) in enumerate(pairs)
        for p in range(rank)
    }
    top = len(literals)

    def eq(a, b, p):
        return literals[min(a, b), max(a, b), p]

    with Cadical195() as solver:
        for a, b, c in itertools.combinations(range(n), 3):
            for p in range(rank):
                ab, bc, ac = eq(a, b, p), eq(b, c, p), eq(a, c, p)
                for first, second, implied in (
                    (ab, bc, ac),
                    (ab, ac, bc),
                    (bc, ac, ab),
                ):
                    solver.add_clause([-first, -second, implied])
        for group in itertools.combinations(range(n), nu + 1):
            solver.add_clause(
                [
                    eq(a, b, p)
                    for a, b in itertools.combinations(group, 2)
                    for p in range(rank)
                ]
            )
        for a, b in itertools.combinations(range(len(fixed)), 2):
            for p in range(rank):
                lit = eq(a, b, p)
                solver.add_clause([lit if fixed[a][p] == fixed[b][p] else -lit])
        if not fixed:
            # Every counterexample has these projected-matching rows in some order.
            for a, b in itertools.combinations(range(min(n, projection)), 2):
                for p in (0, 1):
                    solver.add_clause([-eq(a, b, p)])
        # Each pair of parts has a projected matching of size t+1.
        # The first pair was placed in the first rows when the board was unseeded.
        if n < projection:
            return dict(status="UNSAT", cuts=0)
        for p, q in itertools.combinations(range(rank), 2):
            force_seven = obstruction and (p, q) == (0, 1)
            if not (all_projections or force_seven) or (not fixed and (p, q) == (0, 1)):
                continue
            selected = list(range(top + 1, top + n + 1))
            top += n
            cnf = CardEnc.atleast(selected, 7 if force_seven else t + 1, top_id=top)
            top = max(top, cnf.nv)
            solver.append_formula(cnf.clauses)
            for a, b in pairs:
                for j in (p, q):
                    solver.add_clause([-selected[a], -selected[b], -eq(a, b, j)])
        if nested is not None:
            from nested_seed import add_core

            top = add_core(solver, n, eq, top, fixed, cycle)
        if configure is not None:
            top = configure(solver, eq, top)
        for step in range(iterations):
            solver.conf_budget(conflicts)
            answer = solver.solve_limited()
            if answer is None:
                return dict(status="conflict-limit", cuts=step)
            if not answer:
                return dict(status="UNSAT", cuts=step)
            model = set(solver.get_model())
            rows = [
                tuple(
                    next((b for b in range(a) if eq(a, b, p) in model), a)
                    for p in range(rank)
                )
                for a in range(n)
            ]
            query = cover(rows, t)
            if query is None:
                assert all(
                    any(
                        any(x == y for x, y in zip(rows[a], rows[b]))
                        for a, b in itertools.combinations(group, 2)
                    )
                    for group in itertools.combinations(range(n), nu + 1)
                )
                return dict(status="candidate", cuts=step, rows=rows)
            witnesses = []
            for a in range(n):
                if any(a == b for b, _ in query):
                    continue
                top += 1
                witnesses.append(top)
                for b, p in query:
                    solver.add_clause([-top, -eq(a, b, p)])
            solver.add_clause(witnesses)
        return dict(status="iteration-limit", cuts=iterations)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("rank", type=int, choices=[4, 5])
    ap.add_argument("rows", type=int)
    ap.add_argument("--copies", type=int, default=0)
    ap.add_argument("--trim", type=int, default=0)
    ap.add_argument("--iterations", type=int, default=100)
    ap.add_argument("--conflicts", type=int, default=3000)
    ap.add_argument(
        "--all-projections",
        action="store_true",
        help="also enforce projected matchings in every pair of parts",
    )
    ap.add_argument(
        "--obstruction",
        action="store_true",
        help="test the rank-four residual condition: matching ≤2, no 5-cover, 7 base-disjoint rows",
    )
    ap.add_argument(
        "--mixed",
        action="store_true",
        help="include the 15-row rank-four matching-two extremal seed",
    )
    ap.add_argument("--nested", type=int, help="one-based canonical seven-row seed")
    ap.add_argument(
        "--cycle", action="store_true", help="require a disjointness five-cycle"
    )
    ap.add_argument(
        "--proj5", action="store_true", help="test the rank-five projection lemma"
    )
    args = ap.parse_args()
    assert args.rows > 0 and args.copies >= 0 and 0 <= args.trim < (args.rank - 1) ** 2
    print(
        json.dumps(
            dict(
                parameters=vars(args),
                **run(
                    args.rank,
                    args.rows,
                    args.copies,
                    args.trim,
                    args.iterations,
                    args.conflicts,
                    args.obstruction,
                    args.all_projections,
                    args.mixed,
                    args.nested,
                    args.cycle,
                    args.proj5,
                ),
            )
        )
    )
