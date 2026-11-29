"""Recover an all-host square certificate directly from a full CSDP solution."""

import argparse
import json
from pathlib import Path
import numpy as np
from scipy import sparse
from scipy.linalg import qr


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("hosts", "tables", "published_scores", "snapshot", "fit"):
        p.add_argument(key, type=Path)
    p.add_argument("--trial", type=float, default=0.2865)
    args = p.parse_args()
    c = args.trial

    def load(key):
        return (
            sparse.load_npz(args.tables / (key + ".npz")).astype(float).tocsc() / 5040
        )

    d = np.array(
        [
            int(m).bit_count() / 35
            for n, m in map(str.split, args.hosts.read_text().splitlines())
            if n == "7"
        ]
    )
    E = load("degrees")
    _, R, piv = qr((E.T @ E).toarray(), pivoting=True)
    E = E[:, piv[abs(np.diag(R)) > 1e-12]]
    pub = np.load(args.published_scores) / 5040e14

    def linear(c):
        return sparse.hstack(
            [
                sparse.csc_matrix(pub),
                E,
                -E,
                load("degreefloor") - c * load("degreeweight"),
                0.28688849 * load("degreeweight") - load("degreefloor"),
                *[
                    c * load(f"subsetsize{i}") - load(f"subsetedges{i}")
                    for i in (1, 2, 3)
                ],
                *[load(name) for name in ("local11-2", "local12-3", "local11-1-1")],
            ],
            format="csc",
        )

    source = np.load(args.snapshot)
    idx = source["idx"]
    A = linear(c)[:, idx]
    norm = np.maximum(abs(A).max(axis=0).toarray().ravel(), 1e-10)
    w = np.maximum(source["w"][:-1], 0) / norm
    terms = [
        (("linear", int(i)), float(v)) for i, v in zip(idx, w, strict=True) if v > 1e-14
    ]
    values = d + A @ w
    slope = (linear(1.0)[:, idx] - linear(0.0)[:, idx]) @ w
    b = 0
    for tag in ("gram1", "gram3", "gram5", "curvature4", "subsetGram"):
        if tag == "subsetGram":
            S = load("subsetGramSize")
            A = c * S - load("subsetGramEdges")
            sizes = [2]
        else:
            A = load(tag)
            sizes = np.loadtxt(args.tables / (tag + ".dims"), dtype=int, ndmin=1)
        off = 0
        for k in sizes:
            M = A[:, off : off + k * k]
            off += k * k
            if f"X{b}" not in source:
                continue
            denom = abs(M).max()
            U, V = np.linalg.eigh(source[f"X{b}"])
            G = ((V * np.maximum(U, 0)) @ V.T).ravel() / denom
            values += M @ G
            if tag == "subsetGram":
                slope += S @ G
            terms.append(((str(args.snapshot.resolve()), b, "all"), 1.0))
            b += 1
    endpoint = (values - c * slope) / (1 - slope)
    print(
        "all-host max at trial",
        max(values),
        "positive denominators",
        min(1 - slope),
        "affine cutoff",
        max(endpoint),
        flush=True,
    )
    args.fit.write_text(json.dumps(terms, indent=2) + "\n")


if __name__ == "__main__":
    main()
