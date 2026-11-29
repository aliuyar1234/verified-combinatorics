"""Coarsen and prune an exact witnessed-product certificate, with an exact final gate."""

import argparse
import json
from fractions import Fraction
from pathlib import Path

import numpy as np

from ch6_mul_round import table_scores
from ch6_mul_tune import direction_matrix


def compact(cert, divisor):
    def nearest(v, d):
        return (v + d // 2) // d

    trial = dict(cert)
    trial["linear"] = [
        [*row[:3], w] for row in cert["linear"] if (w := nearest(row[3], divisor**2))
    ]
    for group in ("squares", "products"):
        out = []
        for block in cert[group]:
            fs = []
            for d, row in block["factors"]:
                if group == "products" and block["extension"] == 0:
                    assert row == [[0, 1]]
                    d = nearest(d, divisor**2)
                else:
                    row = [[a, x] for a, y in row if (x := nearest(y, divisor))]
                if d and row:
                    fs.append([d, row])
            if fs:
                out.append(dict(block, factors=fs))
        trial[group] = out
    M, meta = direction_matrix(trial, Fraction(trial["p"], trial["q"]), "all")
    linear = {tuple(row[:3]): row[3] for row in trial["linear"]}
    weight = {
        id(row): d
        for group in ("squares", "products")
        for block in trial[group]
        for d, row in block["factors"]
    }
    coeff = np.array(
        [
            float(linear.get(k, 0) if kind == "linear" else weight[id(row)] * div)
            for kind, k, row, div in meta
        ]
    )
    scores = M @ coeff
    if max(scores) >= 0:
        raise ValueError(f"rounding exhausted the margin: {max(scores)}")
    # Remove higher-degree products first so the resulting score polynomial
    # and its Lean evaluation use the fewest test positions possible.
    mass = np.asarray(abs(M).sum(axis=0)).ravel() * abs(coeff)
    keep = np.ones(len(meta), dtype=bool)
    limit = max(scores) / 8

    def priority(i):
        kind, k, _, _ = meta[i]
        return (-len(k["parents"]) if kind == "products" else 0, mass[i])

    for i in sorted(range(len(meta)), key=priority):
        a, b = M.indptr[i : i + 2]
        js = M.indices[a:b]
        delta = coeff[i] * M.data[a:b]
        if np.all(scores[js] - delta < limit):
            keep[i] = False
            scores[js] -= delta
    keep_linear = {
        k
        for (kind, k, row, div), ok in zip(meta, keep, strict=True)
        if kind == "linear" and ok
    }
    keep_row = {
        id(row)
        for (kind, k, row, div), ok in zip(meta, keep, strict=True)
        if kind != "linear" and ok
    }
    trial["linear"] = [r for r in trial["linear"] if tuple(r[:3]) in keep_linear]
    for group in ("squares", "products"):
        for block in trial[group]:
            block["factors"] = [
                (d, row) for d, row in block["factors"] if id(row) in keep_row
            ]
        trial[group] = [b for b in trial[group] if b["factors"]]
    scores = table_scores(trial)
    best = max((s, h) for h, s in scores.items())
    if best[0] >= 0:
        raise ValueError(f"exact pruning check failed: {best}")
    print("Exact maximum and host", best, flush=True)
    return trial


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--divisor", type=int, default=1)
    args = parser.parse_args()
    result = compact(json.loads(args.certificate.read_text()), args.divisor)
    args.output.write_text(json.dumps(result, separators=(",", ":")) + "\n")
