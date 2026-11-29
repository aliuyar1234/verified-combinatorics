"""Test all six projections of extensions of the 15-edge rank-four tight core."""

from itertools import combinations, product
from pysat.card import CardEnc
from pysat.solvers import Cadical195
from hunt import mixed_core, cover


def disjoint(a, b):
    return all(x != y for x, y in zip(a, b))


def run():
    seed = mixed_core()
    pairs = [g for g in combinations(seed, 2) if disjoint(*g)]
    assert pairs and not any(
        all(disjoint(a, b) for a, b in combinations(g, 2))
        for g in combinations(seed, 3)
    )
    assert cover(seed, 5) is None and cover(seed, 6) is not None
    # Keep just the seven proposed witnesses and the seed. These seven rows
    # introduce at most seven labels per part in addition to the seed's six.
    rows = [
        x
        for x in product(range(13), repeat=4)
        if all(not (disjoint(x, a) and disjoint(x, b)) for a, b in pairs)
    ]
    numbers = list(range(1, len(rows) + 1))
    cnf = CardEnc.atleast(numbers, 7)
    for a, b in combinations(numbers, 2):
        x, y = rows[a - 1], rows[b - 1]
        if disjoint(x, y) and any(disjoint(z, x) and disjoint(z, y) for z in seed):
            cnf.append([-a, -b])
    for g in combinations(numbers, 3):
        if all(disjoint(rows[a - 1], rows[b - 1]) for a, b in combinations(g, 2)):
            cnf.append([-a for a in g])
    for p, q in combinations(range(4), 2):
        with Cadical195(bootstrap_with=cnf.clauses) as solver:
            for a, b in combinations(numbers, 2):
                x, y = rows[a - 1], rows[b - 1]
                if x[p] == y[p] or x[q] == y[q]:
                    solver.add_clause([-a, -b])
            if not solver.solve():
                print(p, q, "UNSAT", len(rows))
                continue
            model = set(solver.get_model())
            chosen = [rows[a - 1] for a in numbers if a in model][:7]
            assert len(chosen) == 7 and all(
                len({row[j] for row in chosen}) == 7 for j in (p, q)
            )
            assert all(
                any(not disjoint(a, b) for a, b in combinations(g, 2))
                for g in combinations(seed + chosen, 3)
            )
            print(p, q, "seven projected witnesses", chosen)


if __name__ == "__main__":
    run()
