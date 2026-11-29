"""Improve a six-position certificate at a new rational threshold with fixed squares."""

import argparse
import json
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy import sparse
from scipy.optimize import linprog

from ch6_sdp import load_tables
from ch6_verify_exact import TABLES, host_scores, maximum


def tune(cert, threshold, radius):
    trial = dict(cert, p=threshold.numerator, q=threshold.denominator)
    exact = host_scores(trial, TABLES)
    hosts, _, rows = load_tables(TABLES, False)
    linear = {tuple(row[:3]): row[3] for row in cert["linear"]}
    keys = sorted(linear)
    index = {key: i for i, key in enumerate(keys)}
    magnitude = max(map(abs, linear.values()))
    base = np.array([exact[h] / (trial["q"] * magnitude) for h in hosts])
    coords = [
        (j, index[k], a - float(threshold) * b) for k, j, a, b in rows if k in index
    ]
    rr, cc, values = zip(*coords, strict=True)
    matrix = sparse.coo_matrix(
        (values, (rr, cc)), shape=(len(hosts), len(keys))
    ).tocsr()
    near = np.flatnonzero(base > -10 * radius)
    cols = np.unique(matrix[near].indices)
    scale = 1e5
    bounds = []
    for i in cols:
        k = keys[i]
        lower = -radius if k[0] == 0 else max(-radius, -linear[k] / magnitude)
        bounds.append((scale * lower, scale * radius))
    lp = linprog(
        np.r_[np.zeros(len(cols)), 1.0],
        A_ub=sparse.hstack([matrix[:, cols], -np.ones((len(hosts), 1))]),
        b_ub=-base * scale,
        bounds=bounds + [(None, None)],
        method="highs-ipm",
        options=dict(
            threads=2,
            run_crossover="off",
            primal_feasibility_tolerance=1e-9,
            dual_feasibility_tolerance=1e-9,
        ),
    )
    if not lp.success:
        raise ValueError(lp.message)
    for i, v in zip(cols, lp.x[:-1], strict=True):
        k = keys[i]
        linear[k] += round(v / scale * magnitude)
        if k[0]:
            linear[k] = max(0, linear[k])
    trial["linear"] = [[*k, v] for k, v in linear.items() if v]
    score, host = maximum(trial, TABLES)
    print(f"Maximum integer score on all 6583 hosts: {score} (host {host})")
    if score >= 0:
        raise ValueError("no strict certificate at the chosen threshold")
    return trial


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("threshold", type=Fraction)
    parser.add_argument("output", type=Path)
    parser.add_argument("--radius", type=float, default=0.0001)
    args = parser.parse_args()
    if args.radius <= 0:
        parser.error("radius must be positive")
    result = tune(json.loads(args.certificate.read_text()), args.threshold, args.radius)
    args.output.write_text(json.dumps(result, separators=(",", ":")) + "\n")
