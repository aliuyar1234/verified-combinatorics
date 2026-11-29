"""Enumerate projected matching seeds modulo row, label and trailing-part permutations."""

import argparse
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations


def partitions(n):
    if n == 0:
        yield ()
        return
    for blocks in partitions(n - 1):
        yield (*blocks, 1 << (n - 1))
        for i in range(len(blocks)):
            yield (*blocks[:i], blocks[i] | 1 << (n - 1), *blocks[i + 1 :])


def seeds(rank):
    n, cap = (7, 2) if rank == 4 else (5, 1)
    parts = sorted(tuple(sorted(b)) for b in partitions(n))
    perms = list(permutations(range(n)))
    transforms = [
        [sum(1 << perm[j] for j in range(n) if mask >> j & 1) for mask in range(1 << n)]
        for perm in perms
    ]

    @lru_cache(None)
    def orbit(col):
        return [tuple(sorted(table[b] for b in col)) for table in transforms]

    # A tuple of columns is admissible iff each (cap+1)-subset contains
    # a pair meeting in one of the trailing parts.
    groups = [sum(1 << i for i in group) for group in combinations(range(n), cap + 1)]
    masks = {
        c: sum(
            1 << i
            for i, g in enumerate(groups)
            if any((b & g).bit_count() >= 2 for b in c)
        )
        for c in parts
    }
    seen = set()
    for cols in combinations_with_replacement(parts, rank - 2):
        covered = 0
        for c in cols:
            covered |= masks[c]
        if covered != (1 << len(groups)) - 1 or cols in seen:
            continue
        seen.update(tuple(sorted(image)) for image in zip(*(orbit(c) for c in cols)))
        yield [
            (i, i, *(next(v for v, b in enumerate(c) if b >> i & 1) for c in cols))
            for i in range(n)
        ]


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("rank", type=int, choices=(4, 5))
    args = ap.parse_args()
    for seed in seeds(args.rank):
        print(" ".join(str(v) for row in seed for v in row))
