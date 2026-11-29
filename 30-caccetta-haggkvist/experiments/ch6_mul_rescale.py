"""Adjust linear multipliers and groups of existing square factors at a nearby density."""

import argparse
import json
from fractions import Fraction
from math import log10
from pathlib import Path

import numpy as np
from scipy import sparse
from scipy.optimize import linprog

from ch6_mul_round import table_scores
from ch6_mul_tune import direction_matrix


def rescale(seed, density, band, lift):
    cert = dict(seed, p=density.numerator, q=density.denominator)
    matrix, columns = direction_matrix(cert, density, "all")
    nlinear = sum(kind == "linear" for kind, *_ in columns)
    keys = [key for _, key, _, _ in columns[:nlinear]]
    linear = {tuple(row[:3]): row[3] for row in cert["linear"]}
    unit = 1e6 / max(map(abs, linear.values()))

    weights = {
        id(row): weight
        for block in cert["squares"] + cert["products"]
        for weight, row in block["factors"]
    }
    groups = {}
    row_group = {}
    entries = []
    indices = []
    for _, block, row, magnitude in columns[nlinear:]:
        weight = weights[id(row)]
        # Comparable factors in a block share a positive multiplier.
        level = int(log10(max(1, magnitude * weight))) // band
        group = groups.setdefault((id(block), level), len(groups))
        row_group[id(row)] = group
        indices.append(group)
        entries.append(weight * magnitude * unit)
    collect = sparse.coo_matrix(
        (entries, (np.arange(len(indices)), indices)), shape=(len(indices), len(groups))
    ).tocsc()
    grouped = (matrix[:, nlinear:] @ collect).tocsc()
    norms = np.maximum(abs(grouped).max(axis=0).toarray().ravel(), 1e-25)
    adjustments = grouped @ sparse.diags(1 / norms)

    degree = max([1] + [len(block["parents"]) for block in cert["products"]])
    scores = table_scores(cert)
    base = np.array(
        [
            score * unit / density.denominator**degree
            for _, score in sorted(scores.items())
        ]
    )
    radius = 1000
    bounds = [
        (-radius, radius)
        if key[0] == 0
        else (-min(radius, unit * linear.get(key, 0)), radius)
        for key in keys
    ] + [(-min(radius, 0.5 * n), min(radius, 0.5 * n)) for n in norms]
    constraints = sparse.hstack(
        [matrix[:, :nlinear], adjustments, -np.ones((len(base), 1))], format="csc"
    )
    result = linprog(
        np.r_[np.zeros(constraints.shape[1] - 1), 1.0],
        A_ub=constraints,
        b_ub=-base,
        bounds=bounds + [(None, None)],
        method="highs-ipm",
        options={
            "threads": 2,
            "time_limit": 130,
            "run_crossover": "off",
            "primal_feasibility_tolerance": 1e-9,
            "dual_feasibility_tolerance": 1e-9,
        },
    )
    print(
        "Retuned groups, solver status, objective",
        len(groups),
        result.message,
        result.fun,
        flush=True,
    )
    if not result.success or result.fun >= 0:
        raise ValueError("no strict solution in the selected directions")
    cert["linear"] = []
    for key, change in zip(keys, result.x[:nlinear], strict=True):
        weight = round((linear.get(key, 0) + change / unit) * lift**2)
        if key[0]:
            weight = max(weight, 0)
        if weight:
            cert["linear"].append([*key, weight])

    multipliers = 1 + result.x[nlinear:-1] / norms
    for kind in ("squares", "products"):
        output = []
        for block in cert[kind]:
            rows = []
            for weight, row in block["factors"]:
                multiplier = multipliers[row_group[id(row)]]
                if kind == "products" and not block["extension"]:
                    rows.append([round(weight * multiplier * lift**2), row])
                else:
                    rows.append(
                        [
                            weight,
                            [
                                [a, round(v * np.sqrt(multiplier) * lift)]
                                for a, v in row
                            ],
                        ]
                    )
            output.append(dict(block, factors=rows))
        cert[kind] = output
    best = max((v, h) for h, v in table_scores(cert).items())
    print("Exact maximum and host", best, flush=True)
    if best[0] >= 0:
        raise ValueError("integer factors failed the exact score test")
    return cert


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seed", type=Path)
    parser.add_argument("threshold", type=Fraction)
    parser.add_argument("output", type=Path)
    parser.add_argument("--band", type=int, default=2)
    parser.add_argument("--lift", type=int, default=10000)
    args = parser.parse_args()
    if args.band < 1 or args.lift < 1:
        parser.error("band and lift must be positive")
    cert = rescale(
        json.loads(args.seed.read_text()), args.threshold, args.band, args.lift
    )
    args.output.write_text(json.dumps(cert, separators=(",", ":")) + "\n")
