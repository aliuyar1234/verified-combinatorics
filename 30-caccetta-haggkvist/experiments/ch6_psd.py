"""Fast exact positivity test using verified degree relations and Schur lower bounds."""

from collections import Counter, defaultdict
from itertools import permutations
from math import gcd

from ch_check import digits, encode


def schur_positive(matrix):
    """Return True only if the symmetric integer matrix is positive definite."""
    matrix = [[x << 64 for x in row] for row in matrix]
    while matrix:
        pivot = matrix[0][0]
        if pivot <= 0:
            return False
        size = len(matrix) - 1
        tail = []
        for i, row in enumerate(matrix[1:]):
            # The exact Schur complement differs from this lower bound by a
            # diagonally dominant symmetric matrix with nonnegative diagonal.
            # Each off-diagonal rounding error has absolute value below one.
            new = [
                row[j + 1] + (-row[0] * matrix[0][j + 1]) // pivot for j in range(size)
            ]
            new[i] -= size
            tail.append(new)
        matrix = tail
    return True


def regular_rank(counts, r, p, q):
    from ch6_check import psd_rank

    labels = sorted({v for pair in counts for v in pair})
    M = [[counts[i, j] for j in labels] for i in labels]
    if any(M[i][j] != M[j][i] for i in range(len(M)) for j in range(i)):
        raise ValueError("asymmetric Gram matrix")
    order = (6 + r) // 2
    relations = defaultdict(Counter)
    for col, h in enumerate(labels):
        g = digits(h, order)
        for tail in permutations(range(r, order)):
            v = tuple(range(r)) + tail
            parent = encode(g, v[:-1])
            for j, u in enumerate(v[:-1]):
                relations[parent, j][col] += q * int(g[u][v[-1]] == 1) - p

    pivots = {}
    for coeff in relations.values():
        row = [coeff[i] for i in range(len(labels))]
        # Only verified null vectors may remove a row and column.
        if any(sum(x * y for x, y in zip(row, a, strict=True)) for a in M):
            continue
        for i, x in enumerate(row):
            if x == 0:
                continue
            if i not in pivots:
                pivots[i] = row
                break
            v = pivots[i]
            row[:] = [v[i] * a - x * b for a, b in zip(row, v, strict=True)]
            d = gcd(*row)
            if d > 1:
                row[:] = [a // d for a in row]
    keep = [i for i in range(len(labels)) if i not in pivots]
    reduced = [[M[i][j] for j in keep] for i in keep]
    if schur_positive(reduced):
        return len(keep)
    reduced_counts = Counter({(i, j): M[i][j] for i in keep for j in keep})
    return psd_rank(reduced_counts)
