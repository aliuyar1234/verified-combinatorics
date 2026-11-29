"""Retune integer square directions and five-root multipliers by a full-host LP."""

import argparse
import json
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy import sparse
from scipy.optimize import linprog

from ch6_mul_round import table_scores
from ch6_mul_sdp import CACHE, load_products
from ch6_sdp import load_tables


def direction_matrix(seed, threshold, mode):
    c = float(threshold)
    hosts, grams, linear = load_tables(CACHE / "tables", False)
    n = len(hosts)
    keys = sorted({key for key, *rest in linear})
    keys_index = {k: i for i, k in enumerate(keys)}
    coords = [(h, keys_index[k], a - c * b) for k, h, a, b in linear]
    ii, jj, vv = zip(*coords)
    cols = [sparse.coo_matrix((vv, (ii, jj)), shape=(n, len(keys))).tocsc()]
    metadata = [("linear", k, None, 1) for k in keys]

    def add(block, table, kind):
        a, b, h, v = table
        # Combine duplicate host/pair entries before multiplying by the square factors.
        extent = int(max(b)) + 1
        pair_ids, inv = np.unique(a.astype(np.int64) * extent + b, return_inverse=True)
        x, y = np.divmod(pair_ids, extent)
        tally = sparse.coo_matrix((v, (h, inv)), shape=(n, len(x))).tocsr()
        directions = []
        for d, row in block["factors"]:
            f = dict(row)
            size = max(map(abs, f.values()), default=0)
            if not size:
                continue
            directions.append(
                np.array([f.get(int(i), 0) / size for i in x])
                * np.array([f.get(int(i), 0) / size for i in y])
            )
            metadata.append((kind, block, row, size * size))
        if directions:
            cols.append(sparse.csc_matrix(tally @ np.array(directions).T))

    for block in seed["squares"]:
        raw = np.asarray(grams[block["roots"], block["type"]], dtype=np.int64)
        add(block, raw.T, "squares")
    by_id = {
        (b["roots"], b["type"], b["extension"], tuple(b["parents"])): b
        for b in seed["products"]
    }
    for (_, r, t, k, s, *parents), data in load_products():
        key = (r, t, s, tuple(parents))
        if key not in by_id:
            continue
        if mode == "single" and k != 1:
            continue
        if mode == "triple" and key != (3, 13, 1, (7,)):
            continue
        h, _, a, b, i, nc = data.T
        add(by_id[key], (a, b, h, nc * (1 - c) ** i * (-c) ** (k - i)), "products")
    M = sparse.hstack(cols, format="csc")
    return M, metadata


def tune(seed, threshold, mode, unit):
    M, metadata = direction_matrix(seed, threshold, mode)
    n = M.shape[0]
    magnitudes = np.maximum(np.asarray(abs(M).max(axis=0).toarray()).ravel(), 1e-20)
    A = M.multiply(1 / magnitudes).tocsc()
    limit = 1e5
    bounds = [
        (-limit, limit) if kind == "linear" and k[0] == 0 else (0, limit)
        for kind, k, _, _ in metadata
    ]
    lp = linprog(
        np.r_[np.zeros(M.shape[1]), 1.0],
        A_ub=sparse.hstack([A, -np.ones((n, 1))]),
        b_ub=np.zeros(n),
        bounds=bounds + [(None, None)],
        method="highs-ipm",
        options={
            "threads": 2,
            "run_crossover": "off",
            "primal_feasibility_tolerance": 1e-9,
            "dual_feasibility_tolerance": 1e-9,
        },
    )
    if not lp.success or lp.fun >= 0:
        raise ValueError(f"no strict LP solution: {lp.message}, objective {lp.fun}")
    result = dict(
        p=threshold.numerator,
        q=threshold.denominator,
        linear=[],
        squares=[],
        products=[],
    )
    blocks = {}
    for (kind, k, row, div), mag, z in zip(
        metadata, magnitudes, lp.x[:-1], strict=True
    ):
        weight = round(z / mag / div * unit / limit)
        if not weight:
            continue
        if kind == "linear":
            result["linear"].append([*k, weight])
        elif weight > 0:
            ident = id(k)
            if ident not in blocks:
                blocks[ident] = dict(k, factors=[])
                result[kind].append(blocks[ident])
            blocks[ident]["factors"].append([weight, row])
    scores = table_scores(result)
    score = max(scores.values())
    print("LP objective", lp.fun, "exact maximum", score, flush=True)
    if score >= 0:
        raise ValueError("retuned integers fail strict negativity")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seed", type=Path)
    parser.add_argument("threshold", type=Fraction)
    parser.add_argument("mode", choices=["triple", "single", "all"])
    parser.add_argument("output", type=Path)
    parser.add_argument("--unit", type=int, default=10**32)
    args = parser.parse_args()
    cert = tune(json.loads(args.seed.read_text()), args.threshold, args.mode, args.unit)
    args.output.write_text(json.dumps(cert, separators=(",", ":")) + "\n")
