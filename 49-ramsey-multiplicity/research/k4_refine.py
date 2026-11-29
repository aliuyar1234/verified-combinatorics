"""Exact single-coordinate refinement of Emirhan Inan's 7680-class K4 witness."""
import argparse
import gzip
import hashlib
import json
from fractions import Fraction
from itertools import product
from pathlib import Path

import numpy as np

SOURCE_SHA = 'cf3f08ce78ca9d31e74dacdf960cac7c9cff00344da67a23e74e4a783f630246'
BASE = Fraction(73070278155526479765345578606645339095483962096083909137,
                2424455836135488232949728695296387575646833376892026880000)


def terms(matrix, i, j, denominator, blue):
    """Coefficients in powers of the varying entry x, in integer D-units."""
    def row(k):
        return denominator - matrix[k] if blue else matrix[k]

    a, b = row(i).copy(), row(j).copy()
    aa, bb = int(a[i]), int(b[j])
    a[[i, j]] = 0
    b[[i, j]] = 0
    # For the linear term, k and l can coincide but neither can equal i or j.
    support = np.flatnonzero((a != 0) & (b != 0))
    u = [int(a[k]) * int(b[k]) for k in support]
    sum_u = sum(u)
    linear = 0
    for k, uk in zip(support, u):
        entries = matrix[k, support].tolist()
        dot = sum(v * t for v, t in zip(u, entries))
        if blue:
            dot = denominator * sum_u - dot
        linear += uk * dot
    quadratic = sum(int(a[k]) * int(b[k]) *
                    (aa * int(a[k]) + bb * int(b[k])) for k in support)
    return [0, 12 * linear, 12 * quadratic, 4 * (aa**3 + bb**3), 6 * aa * bb]


def contribution(coeffs, x):
    return sum(c * x**i for i, c in enumerate(coeffs))


def test():
    # Literal ordered tuples, varying one entry. Includes repeated indices
    # and fractional diagonals, exercising every coefficient for both colours.
    mat = np.array([[2, 4, 1], [4, 1, 3], [1, 3, 4]], dtype=np.int64)
    for blue in (False, True):
        coeffs = terms(mat, 0, 1, 5, blue)
        counts = []
        for x in range(6):
            r = (5 - mat if blue else mat).copy()
            r[0, 1] = r[1, 0] = x
            total = 0
            for a, b, c, d in product(range(3), repeat=4):
                total += int(r[a,b]*r[a,c]*r[a,d]*r[b,c]*r[b,d]*r[c,d])
            counts.append(total - contribution(coeffs, x))
        assert len(set(counts)) == 1


def main():
    p = argparse.ArgumentParser()
    p.add_argument('witness', type=Path)
    p.add_argument('--index', type=int, default=0, help='fractional partner index in row zero')
    args = p.parse_args()
    test()
    assert hashlib.sha256(args.witness.read_bytes()).hexdigest() == SOURCE_SHA
    with gzip.open(args.witness) as f:
        data = json.load(f)
    d = data['edge_probability_denominator']
    mat = np.array(data.pop('red_probability_numerators'), dtype=np.int32)
    m = len(mat)
    assert mat.shape == (7680, 7680) and d == 2**24
    assert np.array_equal(mat, mat.T) and mat.min() >= 0 and mat.max() <= d
    weights = list(map(Fraction, data['block_weights']))
    assert len(weights) == m and len(set(weights)) == 1 and weights[0] > 0
    i = 0
    j = int(np.flatnonzero((mat[i] > 0) & (mat[i] < d))[args.index])
    assert i != j
    red, blue = (terms(mat, i, j, d, b) for b in [False, True])

    def value(x):
        return contribution(red, x) + contribution(blue, d - x)

    # Nonnegative coefficients imply convexity on [0,D].
    lo, hi = 0, d
    while lo < hi:
        mid = (lo + hi) // 2
        if value(mid) <= value(mid + 1):
            hi = mid
        else:
            lo = mid + 1
    old = int(mat[i,j])
    gain = Fraction(value(old) - value(lo), m**4 * d**6)
    print('pair, old numerator, new numerator:', (i, j), old, lo)
    print('density decrease:', gain, float(gain))
    print('result using source baseline:', BASE - gain)
    assert gain > 0


if __name__ == '__main__':
    main()
