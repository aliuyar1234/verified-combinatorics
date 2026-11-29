"""Deform the published Gram factors and rescore all hosts after each step.

A diagonal multiplier on each flag (a row of the factor) preserves positivity.
The linear program uses the derivative; backtracking uses the quadratic itself.
"""

import argparse
import bz2
import json
from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path

import numpy as np
from scipy import sparse
from scipy.optimize import linprog


def published_basis(published, r):
    k = (7 + r) // 2
    triples = sorted(combinations(range(k), 3), key=lambda e: e[::-1])
    bits = {e: 1 << j for j, e in enumerate(triples)}

    def mask(flag, perm):
        digits = flag.split(":")[1]
        return sum(
            bits[tuple(sorted(perm[int(v) - 1] for v in digits[j : j + 3]))]
            for j in range(0, len(digits), 3)
        )

    blocks = []
    for t, (kind, flags, data) in enumerate(
        zip(
            published["types"],
            published["flags"],
            published["r_matrices"],
            strict=True,
        )
    ):
        if int(kind.split(":")[0]) != r:
            continue
        root = min(permutations(range(r)), key=lambda p: mask(kind, p))
        tails = [root + p for p in permutations(range(r, k))]
        codes = [min(mask(f, p) for p in tails) for f in flags]
        assert len(codes) == len(set(codes))
        order = np.argsort(codes)
        R = np.array([[float(Fraction(x)) for x in row] for row in data])
        blocks.append((mask(kind, root), t, R, order))

    return sorted(blocks)


def matrices(published, tables, weighted=True):
    for r in (1, 3, 5):
        blocks = published_basis(published, r)

        table = sparse.load_npz(tables / f"gram{r}.npz").tocsc()
        dims = np.loadtxt(tables / f"gram{r}.dims", dtype=int, ndmin=1)
        offset = 0
        for size, (_, t, R, order) in zip(dims, sorted(blocks), strict=True):
            assert len(R) == size
            pairs = table[:, offset : offset + size**2].tocoo()
            offset += size**2
            a, b = order[pairs.col // size], order[pairs.col % size]
            G = R @ R.T
            mat = sparse.csr_matrix(
                (
                    pairs.data * (G[a, b] if weighted else 1) / 5040,
                    (pairs.row, a * size + b),
                ),
                shape=pairs.shape,
            )
            yield t, size, mat if weighted else (mat, G)
        assert offset == table.shape[1]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("hosts", "tables", "scores", "published", "out"):
        p.add_argument(name, type=Path)
    p.add_argument("--iterations", type=int, default=30)
    p.add_argument("--step", type=float, default=0.02)
    args = p.parse_args()
    density = np.array(
        [
            int(v).bit_count() / 35
            for n, v in map(str.split, args.hosts.read_text().splitlines())
            if n == "7"
        ]
    )
    pub = json.loads(bz2.decompress(args.published.read_bytes()))
    blocks = sorted(matrices(pub, args.tables))
    ref = np.load(args.scores).astype(float) / 5040e14

    # J is the derivative from the first factor in each symmetric flag pair.
    def score(x, jacobian=False):
        parts = []
        for (t, size, mat), v in zip(blocks, x, strict=True):
            if jacobian:
                ids = np.arange(size**2)
                B = sparse.csr_matrix(
                    (2 * v[ids % size], (ids, ids // size)), shape=(size**2, size)
                )
                parts.append(mat @ B)
            else:
                parts.append(mat @ np.outer(v, v).ravel())
        return (
            sparse.hstack(parts, format="csr") if jacobian else np.column_stack(parts)
        )

    x = [np.ones(k) for _, k, _ in blocks]
    raw = score(x)
    assert np.max(abs(raw - ref)) < 1e-12
    y = density + raw.sum(axis=1)
    trust = args.step
    for it in range(args.iterations):
        J = score(x, True)
        # Solve near the largest scores first, then check the actual nonlinear
        # inequalities on the complete catalog before accepting the update.
        active = np.flatnonzero(y > y.max() - max(trust * 0.1, 2e-6))
        A = sparse.hstack([J[active], -np.ones((len(active), 1))], format="csc")
        sol = linprog(
            np.r_[np.zeros(J.shape[1]), 1.0],
            A_ub=A,
            b_ub=(y.max() - y[active]) / trust,
            bounds=[(-1, 1)] * J.shape[1] + [(None, None)],
            method="highs-ipm",
        )
        if not sol.success:
            raise RuntimeError(sol.message)
        dx = np.split(trust * sol.x[:-1], np.cumsum([len(v) for v in x])[:-1])
        # Evaluate the quadratic exactly along the line, up to machine precision.
        linear = J @ np.concatenate(dx)
        quad = score(dx).sum(axis=1)
        alphas = 0.5 ** np.arange(26)
        values = [np.max(y + a * linear + a * a * quad) for a in alphas]
        i = int(np.argmin(values))
        alpha = alphas[i]
        if values[i] >= y.max():
            break
        x = [v + alpha * d for v, d in zip(x, dx, strict=True)]
        y = density + score(x).sum(axis=1)
        print(
            it,
            "active",
            len(active),
            "step",
            trust * alpha,
            "maximum",
            y.max(),
            flush=True,
        )
        np.savez(
            args.out, **{f"block{t}": v for (t, _, _), v in zip(blocks, x, strict=True)}
        )
        trust = min(args.step, max(1e-7, trust * alpha * 2))


if __name__ == "__main__":
    main()
