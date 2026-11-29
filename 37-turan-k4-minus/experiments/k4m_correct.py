"""Optimize nonnegative weights on the published blocks and new rooted rows."""

import argparse
import json
from fractions import Fraction
from pathlib import Path
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog


def main():
    p = argparse.ArgumentParser()
    for a in ("hosts", "tables", "published_scores", "out"):
        p.add_argument(a, type=Path)
    p.add_argument("--level", type=int, choices=range(1, 5), default=2)
    p.add_argument("--target", type=Fraction, default=Fraction(28688, 100000))
    args = p.parse_args()
    target = args.target
    h = [
        int(v)
        for n, v in map(str.split, args.hosts.read_text().splitlines())
        if n == "7"
    ]
    d = np.array([x.bit_count() / 35 for x in h])

    def table(s):
        return sp.load_npz(args.tables / (s + ".npz")).astype(float)

    blocks = [
        (
            "frv",
            sp.csr_matrix(
                np.load(args.published_scores).astype(float) / (10**14 * 5040)
            ),
        )
    ]
    eq = table("degrees") / 5040 if args.level >= 2 else sp.csr_matrix((len(h), 0))
    if args.level >= 2:
        blocks.append(
            (
                "floor",
                (table("degreefloor") - float(target) * table("degreeweight")) / 5040,
            )
        )
        blocks.append(
            ("ceil", (0.28688849 * table("degreeweight") - table("degreefloor")) / 5040)
        )
    if args.level >= 3:
        for key in ("local11-2", "local12-3", "local11-1-1"):
            blocks.append((key, table(key) / 5040))
    if args.level >= 4:
        for i in (1, 2, 3):
            blocks.append(
                (
                    "subset" + str(i),
                    (
                        float(target) * table("subsetsize" + str(i))
                        - table("subsetedges" + str(i))
                    )
                    / 5040,
                )
            )
    A = sp.hstack([b for _, b in blocks], format="csr")
    norm = np.maximum(abs(A).max(axis=0).toarray().ravel(), 1e-12)
    en = (
        np.maximum(abs(eq).max(axis=0).toarray().ravel(), 1e-12)
        if eq.shape[1]
        else np.array([])
    )
    B = A.multiply(1 / norm).tocsc()
    E = eq.multiply(1 / en).tocsc()
    active = set(range(14))
    if args.level >= 4:
        active.update(range(A.shape[1] - 21, A.shape[1]))
    for it in range(100):
        act = sorted(active)
        selected_rows = B[:, act].T
        equality = sp.vstack([np.ones(len(h)), E.T], format="csc")
        sol = linprog(
            -d,
            A_ub=-selected_rows,
            b_ub=np.zeros(len(act)),
            A_eq=equality,
            b_eq=np.r_[1.0, np.zeros(E.shape[1])],
            bounds=(0, None),
            method="highs",
            options={
                "dual_feasibility_tolerance": 1e-9,
                "primal_feasibility_tolerance": 1e-9,
            },
        )
        if not sol.success:
            raise ValueError(sol.message)
        dual = np.zeros(A.shape[1])
        dual[act] = -sol.ineqlin.marginals / norm[act]
        free = sol.eqlin.marginals[1:] / en
        # With primal constraints A*x >= 0 the certificate score is d+A*w.
        raw = d + A @ dual + eq @ free
        print(it, "candidate", raw.max(), "LP", -sol.fun, "rows", len(act), flush=True)
        scale = 10**10

        def pack(v):
            return [
                [i, round(float(x) * scale)]
                for i, x in enumerate(v)
                if round(float(x) * scale)
            ]

        coeffs = {}
        offset = 0
        for name, mat in blocks:
            coeffs[name] = pack(dual[offset : offset + mat.shape[1]])
            offset += mat.shape[1]
        coeffs["degrees"] = pack(free)
        args.out.write_text(
            json.dumps(
                dict(
                    target=[target.numerator, target.denominator],
                    scale=scale,
                    weights=coeffs,
                ),
                indent=1,
            )
            + "\n"
        )
        residual = B.T @ sol.x
        bad = [
            int(j)
            for j in np.argsort(residual)[:50]
            if residual[j] < -1e-8 and j not in active
        ]
        if not bad:
            break
        active.update(bad)


if __name__ == "__main__":
    main()
