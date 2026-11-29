"""Verify all covering colorings, then ask SAT for any uncovered K4-free circulant."""

from itertools import combinations
import subprocess
import sys
from pysat.solvers import Cadical195


def check(n, generator, validator):
    output = subprocess.run(
        [generator, str(n), "--cover"], stdout=subprocess.PIPE, check=True
    )
    validated = subprocess.run(
        [validator, str(n)], input=output.stdout, stdout=subprocess.PIPE, check=True
    )
    masks = [int(line) for line in validated.stdout.splitlines()]
    assert len(masks) == len(set(masks))
    dist = lambda i, j: min(abs(i - j), n - abs(i - j))
    with Cadical195() as uncovered:
        # Exclude each possible K4 translated to contain vertex zero.
        conflicts = {
            frozenset(dist(i, j) for i, j in combinations((0,) + t, 2))
            for t in combinations(range(1, n), 3)
        }
        for ds in conflicts:
            uncovered.add_clause([-d for d in ds])
        for mask in masks:
            # Some distance absent from each already colored supergraph must occur.
            uncovered.add_clause(
                [d for d in range(1, n // 2 + 1) if not (mask >> d & 1)]
            )
        if uncovered.solve():
            raise ValueError(f"uncovered graph at order {n}")
    return len(masks)


if __name__ == "__main__":
    gen, validator = map(str, sys.argv[1:3])
    count = sum(check(n, gen, validator) for n in range(4, 61))
    print(
        "Verified avoiding colorings and UNSAT coverage at orders 4 through 60:",
        count,
        "masks",
    )
