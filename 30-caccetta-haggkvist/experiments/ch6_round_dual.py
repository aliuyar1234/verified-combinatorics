"""Round a regular six-host Clarabel dual and write it only after an exact check."""

import argparse
import json
from fractions import Fraction
from pathlib import Path

import numpy as np

from ch6_sdp import basis, load_tables
from ch6_verify_exact import TABLES, maximum


def rounded(solution, threshold, scale, tables):
    if scale <= 0:
        raise ValueError("rounding scale must be positive")
    hosts, grams, linear = load_tables(tables, False)
    if solution["hosts"].tolist() != hosts:
        raise ValueError("expected a full-host solution")
    dual = solution["z"]
    offset = 1 + len(hosts)
    row_keys = sorted({key for key, *_ in linear})
    gram_basis = basis
    if "keep" in solution:
        from ch6_reduced import restricted_basis

        keep = solution["keep"]
        degree = np.zeros(sum(k == 0 for k, _, _ in row_keys))
        degree[keep] = dual[offset : offset + len(keep)]
        dual = np.r_[dual[:offset], degree, dual[offset + len(keep) :]]
        gram_basis = restricted_basis(float(threshold))
    multipliers = []
    for k, t, m in row_keys:
        weight = round(float(dual[offset]) * scale**2)
        offset += 1
        if k:
            weight = max(0, weight)
        if weight:
            multipliers.append([k, t, m, weight])
    squares = []
    for (r, t), entries in sorted(grams.items()):
        flags = sorted({a for x, y, _, _ in entries for a in (x, y)})
        factors = []
        for transform in gram_basis((r, t), flags):
            if not transform:
                continue
            n = max(i for i, _ in transform.values()) + 1
            matrix = np.empty((n, n))
            for j in range(n):
                for i in range(j + 1):
                    matrix[i, j] = matrix[j, i] = dual[offset] / (
                        np.sqrt(2) if i != j else 1
                    )
                    offset += 1
            values, vectors = np.linalg.eigh(matrix)
            for val, vector in zip(values, vectors.T, strict=True):
                if val <= 0:
                    continue
                coeff = [round(float(x) * scale * np.sqrt(float(val))) for x in vector]
                row = [[a, s * coeff[i]] for a, (i, s) in transform.items() if coeff[i]]
                if row:
                    factors.append([1, row])
        if factors:
            squares.append(dict(roots=r, type=t, factors=factors))
    if offset != len(dual):
        raise ValueError("unexpected dual dimension")
    return dict(
        p=threshold.numerator,
        q=threshold.denominator,
        linear=multipliers,
        squares=squares,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solution", type=Path)
    parser.add_argument("threshold", type=Fraction)
    parser.add_argument("output", type=Path)
    parser.add_argument("--tables", type=Path, default=TABLES)
    parser.add_argument("--scale", type=int, default=10**8)
    args = parser.parse_args()
    with np.load(args.solution) as sol:
        cert = rounded(sol, args.threshold, args.scale, args.tables)
    score, host = maximum(cert, args.tables)
    print(f"Maximum integer score on 6583 hosts: {score} (host {host})")
    if score >= 0:
        raise SystemExit("rounding failed")
    args.output.write_text(json.dumps(cert, separators=(",", ":")) + "\n")
