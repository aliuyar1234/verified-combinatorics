"""Reconstruct the published integer Gram terms on locally enumerated hosts."""

import hashlib
from fractions import Fraction
from itertools import permutations, combinations
from math import comb
from pathlib import Path
import argparse
import json
import numpy as np


def triples(n):
    return sorted(combinations(range(n), 3), key=lambda t: t[::-1])


def main():
    parser = argparse.ArgumentParser()
    for arg in ("published", "images", "out"):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    raw = args.published.read_bytes()
    assert (
        hashlib.sha256(raw).hexdigest()
        == "3d043d1c6edc5e518811e3f2f0b3c8401c7fc101c8e6b24cac94d962d3836ad4"
    )
    cert = json.loads(raw)
    perms = list(permutations(range(7)))
    perm_index = {p: i for i, p in enumerate(perms)}
    H = np.memmap(args.images, mode="r", dtype=np.uint64).reshape(-1, 5040)
    scores = np.empty((len(H), len(cert["types"])), dtype=np.int64)
    for t, (type_name, flags, R, D) in enumerate(
        zip(cert["types"], cert["flags"], cert["r_matrices"], cert["qdash_matrices"])
    ):
        r = int(type_name[0])
        k = (7 + r) // 2
        assert all(entry == int(j == 0) for row in D for j, entry in enumerate(row))

        def integer(x):
            v = Fraction(x) * 10**7
            assert v.denominator == 1
            return v.numerator

        factors = np.array([[integer(x) for x in row] for row in R], dtype=np.int64)
        # Cauchy-Schwarz bounds every dot product, including partial sums.
        largest = max(sum(int(x) ** 2 for x in row) for row in factors)
        assert largest < 2**63
        gram = factors @ factors.T
        lut = np.full(1 << comb(k, 3), -1, dtype=np.int32)
        ids = {edge: i for i, edge in enumerate(triples(k))}
        for i, s in enumerate(flags):
            digits = s.partition(":")[2]
            edges = [
                tuple(int(v) - 1 for v in digits[j : j + 3])
                for j in range(0, len(digits), 3)
            ]
            for suffix in permutations(range(r, k)):
                order = tuple(range(r)) + suffix
                h = sum(
                    1 << ids[tuple(sorted(order[x] for x in edge))] for edge in edges
                )
                assert lut[h] in (-1, i)
                lut[h] = i
        order = tuple(range(r)) + tuple(range(k, 7)) + tuple(range(r, k))
        idx = [perm_index[tuple(order.index(v) for v in p)] for p in perms]
        mask = (1 << comb(k, 3)) - 1
        for row, h in enumerate(H):
            flags_at = lut[(h & mask).astype(int)]
            ok = flags_at >= 0
            terms = gram[flags_at[ok], flags_at[idx][ok]]
            score = (
                int(terms.sum())
                if len(terms) * largest < 2**63
                else sum(map(int, terms))
            )
            scores[row, t] = score
    np.save(args.out, scores)
    total = [
        Fraction(int(h[0]).bit_count(), 35) + Fraction(sum(map(int, s)), 5040 * 10**14)
        for h, s in zip(H, scores)
    ]
    print("attained published maximum", max(total))
    assert max(total) == Fraction(cert["bound"])


if __name__ == "__main__":
    main()
