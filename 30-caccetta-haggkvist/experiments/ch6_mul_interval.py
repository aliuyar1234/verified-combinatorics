"""Isolate the exact endpoints for the polynomial score certificate."""

import argparse
import json
from fractions import Fraction
from math import comb, gcd, lcm
from pathlib import Path


from ch6_mul_verify import factors
from ch6_verify_exact import TABLES, host_scores


def coefficients(cert):
    from ch6_mul_sdp import load_products

    groups = factors(cert)
    dots = {
        (r, t, s, masks): dot
        for (r, t, k, s), items in groups.items()
        for masks, dot in items
    }
    K = max([1] + [len(key[-1]) for key in dots])
    two = host_scores(dict(cert, p=1, q=2), TABLES)
    three = host_scores(dict(cert, p=1, q=3), TABLES)
    codes = list(two)
    coeffs = [
        [three[h] - two[h], 3 * two[h] - 2 * three[h]] + [0] * (K - 1) for h in codes
    ]
    for (_, r, t, k, s, *masks), data in load_products():
        dot = dots.get((r, t, s, tuple(masks)))
        if dot is None:
            continue
        sums = [[0] * (k + 1) for _ in codes]
        for i, _, a, b, j, n in data.tolist():
            sums[i][j] += dot.get((a, b), 0) * n
        for poly, values in zip(coeffs, sums, strict=True):
            for j, v in enumerate(values):
                if v:
                    for i in range(j + 1):
                        m = k - j + i
                        poly[m] += (-1) ** m * comb(j, i) * v
    return dict(zip(codes, coeffs, strict=True))


def primitive(poly):
    while poly and not poly[-1]:
        poly.pop()
    div = gcd(*poly)
    return [v // div for v in poly] if div else []


def sturm(poly):
    A = primitive(poly.copy())
    B = primitive([i * x for i, x in enumerate(A) if i])
    seq = [A]
    while B:
        seq.append(B)
        R = list(map(Fraction, A))
        while len(R) >= len(B):
            m = R[-1] / B[-1]
            off = len(R) - len(B)
            for i, b in enumerate(B):
                R[i + off] -= m * b
            while R and not R[-1]:
                R.pop()
        scale = lcm(*(x.denominator for x in R))
        A, B = B, primitive([-int(x * scale) for x in R])
    return seq


def value(poly, x):
    a, b = x.as_integer_ratio()
    v = 0
    power = 1
    for c in reversed(poly):
        v = v * a + c * power
        power *= b
    return v


def variation(seq, x):
    vs = [value(poly, x) for poly in seq]
    signs = [v > 0 for v in vs if v]
    return sum(x != y for x, y in zip(signs, signs[1:]))


def interval(polys, c):
    intervals = [[Fraction(0), Fraction(0), None], [Fraction(1), Fraction(1), None]]
    for h, poly in polys.items():
        if value(poly, c) >= 0:
            raise ValueError(f"host {h} is not strictly negative")
        seq = sturm(poly)
        vc = variation(seq, c)
        for side in (0, 1):
            a, b = (intervals[0][0], c) if side == 0 else (c, intervals[1][1])
            va = vc if a == c else variation(seq, a)
            vb = vc if b == c else variation(seq, b)
            if va == vb:
                continue
            for _ in range(105):
                x = (a + b) / 2
                if not value(seq[0], x):
                    x = (2 * a + b) / 3
                vx = variation(seq, x)
                if (side == 0 and vx > vb) or (side == 1 and vx == va):
                    a, va = x, vx
                else:
                    b, vb = x, vx
                if b - a < Fraction(1, 10**24) and va - vb == 1:
                    break
            intervals[side] = [a, b, h]
    # Outward rounding keeps the algebraic root specification compact.
    D = 10**21
    for entry in intervals:
        a, b, h = entry
        if h is not None:
            entry[0] = Fraction((a * D).__floor__(), D)
            entry[1] = Fraction((b * D).__ceil__(), D)
    (l0, l1, lh), (u0, u1, uh) = intervals
    for h, poly in polys.items():
        seq = sturm(poly)
        boundaries = [l0, l1, u0, u1]
        if any(value(seq[0], x) == 0 for x in boundaries if x not in (0, 1)):
            raise ValueError("a bounding rational is a root")
        variations = [variation(seq, x) for x in boundaries]
        counts = [v - w for v, w in zip(variations, variations[1:])]
        if counts != [int(h == lh), 0, int(h == uh)]:
            raise ValueError(f"endpoint isolation failed on {h}: {counts}")
    return intervals


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("certificate", type=Path)
    cert = json.loads(p.parse_args().certificate.read_text())
    ps = coefficients(cert)
    for a, b, h in interval(ps, Fraction(cert["p"], cert["q"])):
        print(
            "Host",
            h,
            "polynomial (lowest power first)",
            primitive(ps[h]) if h is not None else None,
            "isolating bounds",
            a,
            b,
            "approx",
            float((a + b) / 2),
        )
