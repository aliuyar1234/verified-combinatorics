"""Round an all-host fit of fresh semidefinite directions and rooted constraints."""

import argparse
import bz2
import hashlib
import json
import os
from fractions import Fraction
from pathlib import Path
import numpy as np
from scipy import sparse
from scipy.linalg import qr
from k4m_deform import published_basis


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("fit", "tables", "labels", "baseline", "out", "factors"):
        p.add_argument(name, type=Path)
    p.add_argument("--target", type=Fraction, required=True)
    p.add_argument(
        "--trial",
        type=float,
        default=0.2865,
        help="trial density used to scale the two-root subset Gram block",
    )
    args = p.parse_args()
    fit = json.loads(args.fit.read_text())
    start = json.loads(args.baseline.read_text())
    pub = json.loads(
        bz2.decompress((args.baseline.parent / start["published_file"]).read_bytes())
    )
    D = 10**13

    def table(name):
        return (
            sparse.load_npz(args.tables / (name + ".npz")).astype(float).tocsc() / 5040
        )

    E = table("degrees")
    _, R, idx = qr((E.T @ E).toarray(), pivoting=True)
    ei = idx[abs(np.diag(R)) > 1e-12]
    meta = [("published", i, 1) for i in range(14)]

    def group(kind, tag, sign=1, choose=None):
        keys = np.loadtxt(args.labels / (tag + ".labels"), dtype=int, ndmin=1)
        for code in keys if choose is None else keys[choose]:
            meta.append((kind, int(code), sign))

    group("degrees", "degrees", 1, ei)
    group("degrees", "degrees", -1, ei)
    group("floor", "degreefloor")
    group("ceiling", "degreefloor")
    for i in (1, 2, 3):
        group("subset" + str(i), "subsetsize" + str(i))
    for name in ("local11-2", "local12-3", "local11-1-1"):
        group(name, name)
    matrices = {}
    bases = []
    for r in (1, 3, 5):
        mat = table("gram" + str(r))
        off = 0
        for _, t, R, order in published_basis(pub, r):
            k = len(R)
            scale = abs(mat[:, off : off + k * k]).max()
            off += k * k
            matrices[t] = np.zeros((k, k))
            bases.append((t, R, order, scale))
    by_type = {t: R for t, R, _, _ in bases}
    auxiliary = any(tag[0] != "linear" and tag[1] >= 14 for tag, _ in fit)
    if auxiliary:
        for name, sizes in (
            (
                "curvature4",
                np.loadtxt(args.tables / "curvature4.dims", dtype=int, ndmin=1),
            ),
            ("subsetGram", [2]),
        ):
            mat = (
                table(name)
                if name == "curvature4"
                else args.trial * table("subsetGramSize") - table("subsetGramEdges")
            )
            off = 0
            for k in sizes:
                t = len(bases)
                scale = abs(mat[:, off : off + k * k]).max()
                matrices[t] = np.zeros((k, k))
                bases.append((t, None, np.arange(k), scale))
                off += k * k
    multipliers = {}
    eig = {}
    for (src, b, *which), w in fit:
        if src == "linear":
            name, code, sign = meta[b]
            if name == "published":
                matrices[code] += w * (by_type[code] @ by_type[code].T)
            else:
                assert name in (
                    "ceiling",
                    "subset1",
                    "subset2",
                    "subset3",
                    "floor",
                    "degrees",
                    "local11-2",
                    "local12-3",
                    "local11-1-1",
                )
                key = (name, code)
                multipliers[key] = multipliers.get(key, 0) + sign * w
        else:
            assert 0 <= b < len(bases) and w >= 0
            t, _, order, scale = bases[b]
            if isinstance(which[0], str) and which[0].startswith("factor"):
                with np.load(src) as data:
                    F = data[which[0]]
                G = F @ F.T
            else:
                if (src, b) not in eig:
                    with np.load(src) as data:
                        a, V = np.linalg.eigh(data[f"X{b}"])
                    eig[src, b] = np.maximum(a, 0), V
                a, V = eig[src, b]
                if which[0] == "all":
                    G = (V * a) @ V.T
                else:
                    v = V[:, which[0]]
                    G = np.outer(v, v)
            matrices[t][np.ix_(order, order)] += (w / scale) * G
    factors = []
    for t in range(len(bases)):
        G = matrices[t]
        # A small positive diagonal makes the numerical Cholesky possible.
        # Only the integer factor and its exact all-host scores certify the output.
        if not np.any(G):
            factors.append([[0] * len(G) for _ in G])
            continue
        jitter = max(1e-14, 2e-14 * np.max(abs(G)))
        L = np.linalg.cholesky((G + G.T) * 0.5 + jitter * np.eye(len(G)))
        assert np.all(np.isfinite(L)) and abs(L).max() * D < 2**63
        factors.append(np.rint(L * D).astype(np.int64).tolist())
    raw = json.dumps(factors, separators=(",", ":")).encode()
    args.factors.write_bytes(bz2.compress(raw))
    extra_scale = 10**8 if any(kind == "ceiling" for kind, _ in multipliers) else 1
    if extra_scale > 1:
        start["degree_ceiling"] = [28688849, 10**8]
    start.update(
        p=args.target.numerator,
        q=args.target.denominator,
        block_weights=[D * extra_scale] * 14,
        factor_denominator=D,
        weight_denominator=D * extra_scale,
        integer_factors_file=os.path.relpath(
            args.factors.resolve(), args.out.parent.resolve()
        ),
        integer_factors_sha256=hashlib.sha256(raw).hexdigest(),
        published_file=os.path.relpath(
            (args.baseline.parent / start["published_file"]).resolve(),
            args.out.parent.resolve(),
        ),
        root_rows=[
            dict(kind=kind, colex_mask=m, weight=extra_scale * round(w * D))
            for (kind, m), w in sorted(multipliers.items())
            if round(w * D)
        ],
    )
    args.out.write_text(json.dumps(start, indent=2) + "\n")


if __name__ == "__main__":
    main()
