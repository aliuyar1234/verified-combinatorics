"""Recover integer polynomial scores from a witnessed-product Clarabel dual."""

import argparse
import json
from fractions import Fraction
from pathlib import Path

import numpy as np

from ch6_mul_sdp import load_products, product_cones
from ch6_mul_verify import factors
from ch6_round_dual import rounded
from ch6_verify_exact import TABLES, host_scores


def table_scores(cert):
    base = host_scores(cert, TABLES)
    codes = list(base)
    groups = factors(cert)
    K = max([1] + [k for r, t, k, s in groups])
    p, q = cert["p"], cert["q"]
    scores = [base[h] * q ** (K - 1) for h in codes]
    dots = {
        (r, t, tuple(masks), s): dot
        for (r, t, k, s), items in groups.items()
        for masks, dot in items
    }
    for (_, r, t, k, s, *masks), arr in load_products():
        dot = dots.get((r, t, tuple(masks), s))
        if dot is None:
            continue
        powers = [q ** (K - k) * (q - p) ** i * (-p) ** (k - i) for i in range(k + 1)]
        for h, _, a, b, i, n in arr.tolist():
            scores[h] += dot.get((a, b), 0) * n * powers[i]
    return dict(zip(codes, scores, strict=True))


def recover(sol, threshold, selection, scale):
    if bool(sol.get("union", False)):
        raise ValueError("this rounding format covers intersection-witness products")
    mats, _, layout = product_cones(
        float(threshold), sol["hosts"], selection, split=bool(sol.get("split", False))
    )
    total = sum(m.shape[0] for m in mats)
    start = len(sol["z"]) - total
    cert = rounded(dict(sol, z=sol["z"][:start]), threshold, scale, TABLES)
    extra = {}
    for (meta, transform), mat in zip(layout, mats, strict=True):
        _, r, t, k, s, *masks = meta
        m = mat.shape[0]
        z = sol["z"][start : start + m]
        start += m
        rows = []
        if s:
            n = 1 + max(i for i, _ in transform.values())
            i, j = np.tril_indices(n)
            Q = np.empty((n, n))
            Q[i, j] = Q[j, i] = z / np.where(i == j, 1, np.sqrt(2.0))
            values, vecs = np.linalg.eigh(Q)
            for val, vec in zip(values, vecs.T, strict=True):
                if val <= 0:
                    continue
                coeff = [round(float(x) * scale * np.sqrt(val)) for x in vec]
                row = [
                    [a, sign * coeff[i]]
                    for a, (i, sign) in transform.items()
                    if coeff[i]
                ]
                if row:
                    rows.append([1, row])
        else:
            d = round(float(z[0]) * scale**2)
            if d > 0:
                rows = [[d, [[0, 1]]]]
        if rows:
            block = extra.setdefault(
                (r, t, s, tuple(masks)),
                dict(roots=r, type=t, extension=s, parents=masks, factors=[]),
            )
            block["factors"].extend(rows)
    cert["products"] = list(extra.values())
    return cert


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solution", type=Path)
    parser.add_argument("threshold", type=Fraction)
    parser.add_argument("selection", choices=["single", "all"])
    parser.add_argument("output", type=Path)
    parser.add_argument("--scale", type=int, default=10**10)
    args = parser.parse_args()
    with np.load(args.solution) as sol:
        cert = recover(sol, args.threshold, args.selection, args.scale)
    maximum = max((v, h) for h, v in table_scores(cert).items())
    print("Maximum exact table score and host", maximum)
    if maximum[0] >= 0:
        raise SystemExit("strict negativity failed")
    args.output.write_text(json.dumps(cert, separators=(",", ":")) + "\n")
