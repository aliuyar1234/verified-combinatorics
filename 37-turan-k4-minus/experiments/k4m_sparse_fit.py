"""Retune individual Cholesky and spectral squares against every host, then remove unused columns."""

import argparse
import bz2
from collections import defaultdict
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path

import numpy as np
from scipy import sparse
from scipy.optimize import linprog
from k4m_deform import matrices


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for k in ("hosts", "tables", "record", "output", "factors"):
        p.add_argument(k, type=Path)
    p.add_argument("--trial", type=Fraction, default=Fraction(28682, 100000))
    p.add_argument("--radius", type=float, default=0.015)
    p.add_argument(
        "--labels", type=Path, help="label directory if separate from the tables"
    )
    args = p.parse_args()
    label_dir = args.labels or args.tables
    cert = json.loads(args.record.read_text())
    D = cert["factor_denominator"]
    W = cert["weight_denominator"]
    extra, remainder = divmod(W, D)
    assert not remainder and extra > 0 and cert["block_weights"] == [W] * 14
    ceiling = Fraction(*cert["degree_ceiling"]) if "degree_ceiling" in cert else None
    src = (args.record.parent / cert["published_file"]).resolve()
    pub = json.loads(bz2.decompress(src.read_bytes()))
    integer = json.loads(
        bz2.decompress((args.record.parent / cert["integer_factors_file"]).read_bytes())
    )
    assert len(integer) == 14
    d = np.array(
        [
            int(m).bit_count() / 35
            for n, m in map(str.split, args.hosts.read_text().splitlines())
            if n == "7"
        ]
    )
    columns = []
    initial = []
    vectors = []
    blocks = []
    for t, k, (A, _) in sorted(matrices(pub, args.tables, weighted=False)):
        F = np.array(integer[t], dtype=float) / D
        eigen, V = np.linalg.eigh(F @ F.T)
        for family, U in enumerate([F, V * np.sqrt(np.maximum(eigen, 0))]):
            for u in U.T:
                if max(abs(u)) < 1e-9:
                    continue
                col = A @ np.outer(u, u).ravel()
                if max(abs(col)) < 1e-14:
                    continue
                columns.append(col)
                initial.append(1 - family)
                vectors.append(u)
                blocks.append(t)
    nf = len(columns)
    roots = {
        (row["kind"], row["colex_mask"]): row["weight"] / W for row in cert["root_rows"]
    }
    tags = []
    signed = []
    degree_families = [("degrees", "degrees"), ("floor", "degreefloor")]
    if ceiling is not None:
        degree_families.append(("ceiling", "degreefloor"))
    for kind, name in degree_families + [
        (name, name) for name in ("local11-2", "local12-3", "local11-1-1")
    ]:
        table = (
            sparse.load_npz(args.tables / (name + ".npz")).astype(float).tocsc() / 5040
        )
        if kind == "floor":
            table -= (
                float(args.trial)
                * sparse.load_npz(args.tables / "degreeweight.npz")
                / 5040
            )
        if kind == "ceiling":
            table = (
                float(ceiling)
                * sparse.load_npz(args.tables / "degreeweight.npz")
                / 5040
                - table
            )
        labels = np.loadtxt(label_dir / (name + ".labels"), dtype=int)
        for j, mask in enumerate(labels):
            key = kind, int(mask)
            if kind != "floor" and key not in roots:
                continue
            col = table[:, j].toarray().ravel()
            if not np.any(col):
                continue
            if kind == "degrees":
                signed.append(len(columns))
            tags.append(key)
            columns.append(col)
            initial.append(roots.get(key, 0.0))
    assert set(roots) <= set(tags)
    A = np.column_stack(columns)
    del columns
    norm = np.max(abs(A), axis=0)
    A /= norm
    x0 = np.array(initial) * norm
    base = d + A @ x0
    pool = np.argsort(base)[-1200:]
    bounds = [(-v * 1e6, args.radius * 1e6) for v in x0]
    for j in signed:
        bounds[j] = (-args.radius * 1e6, args.radius * 1e6)
    center = float(args.trial)
    for it in range(40):
        sol = linprog(
            np.r_[np.zeros(len(x0)), 1.0],
            A_ub=np.column_stack([A[pool], -np.ones(len(pool))]),
            b_ub=(center - base[pool]) * 1e6,
            bounds=bounds + [(None, None)],
            method="highs-ipm",
            options={
                "primal_feasibility_tolerance": 1e-9,
                "dual_feasibility_tolerance": 1e-9,
            },
        )
        if not sol.success:
            raise RuntimeError(sol.message)
        shift = sol.x[:-1] / 1e6
        scores = base + A @ shift
        print(it, len(pool), nf, center + sol.fun / 1e6, max(scores), flush=True)
        missing = np.setdiff1d(
            np.flatnonzero(scores > center + sol.fun / 1e6 + 5e-11), pool
        )
        if not len(missing):
            break
        pool = np.union1d(pool, missing[np.argsort(scores[missing])[-250:]])
    else:
        raise RuntimeError("All-host separation did not finish")
    weights = (x0 + shift) / norm
    active = defaultdict(list)
    for t, u, w in zip(blocks, vectors, weights[:nf], strict=True):
        if w > 1e-12:
            active[t].append(u * np.sqrt(w))
    result = []
    counts = []
    for t, matrix in enumerate(integer):
        k = len(matrix)
        cols = active[t]
        counts.append(len(cols))
        F = np.column_stack(cols) if cols else np.zeros((k, 0))
        if F.shape[1] > k:
            F = np.linalg.qr(F.T, mode="reduced")[1].T
        R = np.zeros((k, k), dtype=np.int64)
        assert abs(F).max(initial=0) * D < 2**59
        R[:, : F.shape[1]] = np.rint(F * D).astype(np.int64)
        result.append(R.tolist())
    raw = json.dumps(result, separators=(",", ":")).encode()
    args.factors.write_bytes(bz2.compress(raw))
    cert.update(
        published_file=os.path.relpath(src, args.output.parent.resolve()),
        integer_factors_file=os.path.relpath(
            args.factors.resolve(), args.output.parent.resolve()
        ),
        integer_factors_sha256=hashlib.sha256(raw).hexdigest(),
        root_rows=[
            dict(kind=k, colex_mask=m, weight=extra * int(round(w * D)))
            for (k, m), w in zip(tags, weights[nf:], strict=True)
            if round(w * D)
        ],
    )
    # On every host, the coefficient of trial in the running score comes only from floors.
    floorweights = {
        m: w for (k, m), w in zip(tags, weights[nf:], strict=True) if k == "floor"
    }
    labels = np.loadtxt(label_dir / "degreefloor.labels", dtype=int)
    slope = (
        -(
            sparse.load_npz(args.tables / "degreeweight.npz")
            @ np.array([floorweights.get(m, 0.0) for m in labels])
        )
        / 5040
    )
    endpoint = max((scores - center * slope) / (1 - slope))
    target = Fraction(int(np.ceil((endpoint + 5e-10) * 1e9)), 10**9)
    cert.update(p=target.numerator, q=target.denominator)
    args.output.write_text(json.dumps(cert, indent=2) + "\n")
    print(
        "active square counts",
        counts,
        "total",
        sum(counts),
        "endpoint",
        endpoint,
        "proposed threshold",
        target,
        flush=True,
    )


if __name__ == "__main__":
    main()
