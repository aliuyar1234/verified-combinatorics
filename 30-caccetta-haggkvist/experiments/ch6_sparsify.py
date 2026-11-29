"""Drop individual Gram squares and linear rows, then recheck strict negativity exactly."""

import argparse
import json
from pathlib import Path

import numpy as np
from scipy import sparse

from ch6_sdp import load_tables
from ch6_verify_exact import TABLES, maximum


def simplify(cert, divisor):
    p, q = cert["p"], cert["q"]

    def nearest(v, d):
        return (v + d // 2) // d

    linear = {tuple(row[:3]): nearest(row[3], divisor**2) for row in cert["linear"]}
    hosts, blocks, rows = load_tables(TABLES, False)
    keys = sorted(linear)
    idx = {k: i for i, k in enumerate(keys)}
    matrix = sparse.coo_matrix(
        (
            [linear[k] * (q * a - p * b) for k, j, a, b in rows if k in idx],
            (
                [j for k, j, a, b in rows if k in idx],
                [idx[k] for k, j, a, b in rows if k in idx],
            ),
        ),
        shape=(len(hosts), len(keys)),
        dtype=np.float64,
    ).tocsc()
    matrices = [matrix]
    rounded = []
    for block in cert["squares"]:
        r, t = block["roots"], block["type"]
        entries = blocks[r, t]
        pairs = sorted({(a, b) for a, b, _, _ in entries})
        index = {pair: i for i, pair in enumerate(pairs)}
        tally = sparse.coo_matrix(
            (
                [q * n for a, b, j, n in entries],
                (
                    [j for a, b, j, n in entries],
                    [index[a, b] for a, b, j, n in entries],
                ),
            ),
            shape=(len(hosts), len(pairs)),
        ).tocsr()
        vectors = []
        square = []
        for d, factor in block["factors"]:
            row = {a: nearest(v, divisor) for a, v in factor}
            row = {a: v for a, v in row.items() if v}
            square.append([d, list(map(list, row.items()))])
            vectors.append([float(d * row.get(a, 0) * row.get(b, 0)) for a, b in pairs])
        matrices.append(sparse.csc_matrix(tally @ np.array(vectors).T))
        rounded.append(dict(block, factors=square))
    M = sparse.hstack(matrices, format="csc")
    scores = np.ravel(M.sum(axis=1))
    limit = float(max(scores)) / 4
    if limit >= 0:
        raise ValueError("coarsening removed the available slack")
    keep = np.ones(M.shape[1], dtype=bool)
    for col in np.argsort(np.ravel(abs(M).sum(axis=0))):
        a, b = M.indptr[col : col + 2]
        js = M.indices[a:b]
        v = M.data[a:b]
        if np.all(scores[js] - v < limit):
            scores[js] -= v
            keep[col] = False
    result = dict(
        p=p,
        q=q,
        linear=[[*k, linear[k]] for i, k in enumerate(keys) if keep[i]],
        squares=[],
    )
    i = len(keys)
    for block in rounded:
        fs = [row for j, row in enumerate(block["factors"]) if keep[i + j]]
        i += len(block["factors"])
        if fs:
            result["squares"].append(dict(block, factors=fs))
    top, h = maximum(result, TABLES)
    print(
        "retained",
        len(result["linear"]),
        "linear rows and",
        sum(len(b["factors"]) for b in result["squares"]),
        "squares; exact maximum",
        top,
        "on host",
        h,
        flush=True,
    )
    if top >= 0:
        raise ValueError("integer verification rejected the candidate")
    return result


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("certificate", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("--divisor", type=int, default=1)
    args = ap.parse_args()
    if args.divisor <= 0:
        ap.error("divisor must be positive")
    out = simplify(json.loads(args.certificate.read_text()), args.divisor)
    args.output.write_text(json.dumps(out, separators=(",", ":")) + "\n")
