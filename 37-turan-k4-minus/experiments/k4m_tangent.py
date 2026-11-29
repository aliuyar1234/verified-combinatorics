"""Jointly fit five columns per ordinary Gram block and signed degree terms.

The quadratic program chooses a tangent step. Line search checks every host
using the full squared factors, including the second-order term.
"""

import numpy as np
from scipy import sparse as sp
from fractions import Fraction
import clarabel
import json
import bz2
from argparse import ArgumentParser
from pathlib import Path
from k4m_deform import matrices


def main():
    parser = ArgumentParser(description=__doc__)
    for name in ("hosts", "tables", "scores", "record", "out"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--iterations", type=int, default=80)
    args = parser.parse_args()
    cert = json.loads(args.record.read_text())
    published = args.record.parent / cert["published_file"]
    d = np.array(
        [
            int(v).bit_count() / 35
            for n, v in map(str.split, args.hosts.read_text().splitlines())
            if n == "7"
        ]
    )
    pub = json.load(bz2.open(published, "rt"))
    blocks = sorted(matrices(pub, args.tables, weighted=False))
    rank = 5
    base = d + np.load(args.scores).astype(float).sum(axis=1) / 5040e14
    factors = []
    sel = []
    for t, k, _ in blocks:
        R = np.array(
            [[float(Fraction(x)) for x in row] for row in pub["r_matrices"][t]]
        )
        idx = np.argsort(np.linalg.norm(R, axis=0))[-rank:]
        factors.append(R[:, idx].copy())
        sel.append(idx)
        base -= blocks[t][2][0] @ (factors[-1] @ factors[-1].T).ravel()
    E = sp.load_npz(args.tables / "degrees.npz").toarray() / 5040
    norm = np.maximum(1e-12, abs(E).max(axis=0))
    E /= norm
    degrees = np.zeros(E.shape[1])

    def score():
        val = base + E @ degrees
        for (t, k, (A, _)), F in zip(blocks, factors):
            val += A @ (F @ F.T).ravel()
        return val

    y = score()
    eta = 0.01
    for it in range(args.iterations):
        host = np.argsort(y)[-1000:]
        J = []
        for (t, k, (A, _)), F in zip(blocks, factors):
            B = A[host].tocoo()
            S = sp.csr_matrix(
                (B.data, (B.row * k + B.col // k, B.col % k)), shape=(len(host) * k, k)
            )
            J.append((2 * (S @ F)).reshape(len(host), -1))
        J = np.column_stack([*J, E[host]])
        normJ = np.maximum(1e-2, np.max(abs(J), axis=0))
        J /= normJ
        Q = J @ J.T
        opt = clarabel.DefaultSettings()
        opt.verbose = False
        opt.max_iter = 120
        opt.tol_feas = 1e-10
        opt.tol_gap_abs = 1e-10
        constraints = sp.vstack(
            [np.ones((1, len(host))), -sp.eye(len(host))], format="csc"
        )
        off = y[host] - y.max()
        prob = clarabel.DefaultSolver(
            sp.csc_matrix(Q),
            -off / eta,
            constraints,
            np.r_[1.0, np.zeros(len(host))],
            [clarabel.ZeroConeT(1), clarabel.NonnegativeConeT(len(host))],
            opt,
        )
        sol = prob.solve()
        delta = -eta * (J.T @ np.array(sol.x)) / normJ
        linear = E @ delta[-len(degrees) :]
        quad = np.zeros(len(d))
        start = 0
        ds = []
        for (t, k, (A, _)), F in zip(blocks, factors):
            D = delta[start : start + F.size].reshape(F.shape)
            start += F.size
            ds.append(D)
            linear += A @ (D @ F.T + F @ D.T).ravel()
            quad += A @ (D @ D.T).ravel()
        alphas = 0.5 ** np.arange(30)
        maxima = [np.max(y + a * linear + a * a * quad) for a in alphas]
        ind = np.argmin(maxima)
        alpha = alphas[ind]
        print(
            it,
            "max",
            y.max(),
            "new",
            maxima[ind],
            "eta",
            eta,
            "alpha",
            alpha,
            "mindir",
            np.linalg.norm(delta),
            "status",
            sol.status,
            flush=True,
        )
        if maxima[ind] >= y.max():
            break
        for F, D in zip(factors, ds):
            F += alpha * D
        degrees += alpha * delta[-len(degrees) :]
        y = score()
        eta = max(1e-8, min(0.2, eta * alpha * 1.5))

    scale = 10**15
    cert.update(
        p=28688848221,
        q=10**11,
        weight_denominator=scale,
        block_weights=[scale] * 14,
        factor_denominator=scale,
    )
    cert["replace_columns"] = [
        dict(
            block=t,
            indices=idx.tolist(),
            rows=np.rint(F * scale).astype(np.int64).tolist(),
        )
        for t, (idx, F) in enumerate(zip(sel, factors, strict=True))
    ]
    labels = np.loadtxt(args.tables / "degrees.labels", dtype=int)
    cert["root_rows"] = [
        dict(kind="degrees", colex_mask=int(m), weight=round(w * scale))
        for m, w in zip(labels, degrees / norm, strict=True)
        if round(w * scale)
    ]
    args.out.write_text(json.dumps(cert, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    main()
