"""Retune only linear multipliers after deleting whole witnessed-product blocks."""

import argparse
import json
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy import sparse
from scipy.optimize import linprog

from ch6_mul_round import table_scores
from ch6_sdp import CACHE, load_tables


def size(block):
    return sum(d * sum(abs(v) for _, v in row) ** 2 for d, row in block["factors"])


def retune(seed, c, limit, radius):
    trial = dict(seed, p=c.numerator, q=c.denominator)

    trial["products"] = sorted(seed["products"], key=size, reverse=True)[:limit]
    K = max([1] + [len(b["parents"]) for b in trial["products"]])
    scores = table_scores(trial)
    hosts, _, linear = load_tables(CACHE / "tables", False)
    keys = sorted(set(k for k, *_ in linear))
    idx = {k: i for i, k in enumerate(keys)}
    i, j, vals = zip(*[(h, idx[k], a - float(c) * b) for k, h, a, b in linear])
    L = sparse.coo_matrix((vals, (i, j)), shape=(len(hosts), len(keys))).tocsr()
    initial = {tuple(row[:3]): row[-1] for row in seed["linear"]}
    mag = max(map(abs, initial.values()))
    scale = 1e6
    base = np.array([scores[h] * scale / (c.denominator**K * mag) for h in hosts])
    near = np.flatnonzero(base > -10 * scale * radius)
    cols = np.unique(L[near].indices)
    selected = [keys[i] for i in cols]
    bounds = [
        (-scale * radius, scale * radius)
        if k[0] == 0
        else (-scale * min(radius, initial.get(k, 0) / mag), scale * radius)
        for k in selected
    ]
    lp = linprog(
        np.r_[np.zeros(len(cols)), 1],
        A_ub=sparse.hstack([L[:, cols], -np.ones((len(hosts), 1))]),
        b_ub=-base,
        bounds=bounds + [(None, None)],
        method="highs-ipm",
        options={
            "threads": 2,
            "run_crossover": "off",
            "primal_feasibility_tolerance": 1e-9,
            "dual_feasibility_tolerance": 1e-9,
        },
    )
    print(c, limit, lp.message, lp.fun, flush=True)
    if not lp.success or lp.fun >= 0:
        return None
    trial["linear"] = []
    delta = dict(zip(selected, lp.x[:-1], strict=True))
    for k in keys:
        v = delta.get(k, 0.0)
        weight = initial.get(k, 0) + round(v * mag / scale)
        if k[0]:
            weight = max(0, weight)
        if weight:
            trial["linear"].append([*k, weight])
    best = max((v, h) for h, v in table_scores(trial).items())
    print("Exact maximum and host", best, flush=True)
    return trial if best[0] < 0 else None


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("seed", type=Path)
    p.add_argument("threshold", type=Fraction)
    p.add_argument("limit", type=int)
    p.add_argument("output", type=Path)
    p.add_argument("--radius", type=float, default=0.0001)
    p.add_argument(
        "--max-witnesses",
        type=int,
        help="drop terms above this polynomial degree before LP retuning",
    )
    p.add_argument(
        "--scalar-limit",
        type=int,
        help="keep at most this many pure witness products before retuning",
    )
    a = p.parse_args()
    seed = json.loads(a.seed.read_text())
    if a.max_witnesses is not None:
        seed["products"] = [
            block
            for block in seed["products"]
            if len(block["parents"]) <= a.max_witnesses
        ]
    if a.scalar_limit is not None:
        grams = [b for b in seed["products"] if b["extension"]]
        scalars = [b for b in seed["products"] if not b["extension"]]
        seed["products"] = (
            grams + sorted(scalars, key=size, reverse=True)[: a.scalar_limit]
        )
    cert = retune(seed, a.threshold, a.limit, a.radius)
    if cert is None:
        raise SystemExit("no strict certificate")
    a.output.write_text(json.dumps(cert, separators=(",", ":")) + "\n")
