"""Repair small eigenvalue violations before exact moment rounding."""

import argparse
from fractions import Fraction
from pathlib import Path

import clarabel
import numpy as np
from scipy import linalg, sparse
from scipy.optimize import minimize
from scipy.sparse.linalg import splu

from ch6_mul_sdp import product_cones
from ch6_reduced import restricted_basis
from ch6_sdp import CACHE, load_tables, model


def cuts(matrix, cones, x, margin):
    values = matrix @ x
    unit = np.maximum(abs(matrix) @ x, 1e-22)
    directions, gaps = [], []
    lowest = np.inf
    start = 0
    for cone in cones:
        size = cone.dim
        if type(cone).__name__ == "NonnegativeConeT":
            ids = np.arange(start, start + size)
            relative = values[ids] / unit[ids]
            for j in ids[relative < margin]:
                directions.append(matrix[j : j + 1].toarray().ravel())
                gaps.append(margin * unit[j] - values[j])
            lowest = min(lowest, relative.min())
            start += size
            continue
        i, j = np.tril_indices(size)
        rows = slice(start, start + len(i))
        start += len(i)
        diagonal = i == j
        norm = np.maximum(unit[rows][diagonal], 1e-25) ** -0.5
        entry_scale = norm[i] * norm[j]
        multiplier = np.where(diagonal, 1.0, np.sqrt(2.0))
        block = np.zeros((size, size))
        block[i, j] = block[j, i] = values[rows] * entry_scale / multiplier
        eigenvalues, vectors = np.linalg.eigh(block)
        lowest = min(lowest, eigenvalues[0])
        for k in np.flatnonzero(eigenvalues < margin):
            coeff = vectors[i, k] * vectors[j, k] * multiplier * entry_scale
            directions.append(matrix[rows].T @ coeff)
            gaps.append(margin - eigenvalues[k])
    return np.array(directions), np.array(gaps), lowest


def pooled_correction(matrix, cones, center, scale, F, lu, balance):
    """Collect affine supporting cuts until every full Gram matrix passes."""
    x = center.copy()
    constraints = []
    recent = []
    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.max_iter = 150
    settings.tol_feas = 1e-11
    settings.tol_gap_abs = settings.tol_gap_rel = 1e-12
    for step in range(180):
        H, gaps, lowest = cuts(matrix, cones, x, 3e-8)
        lowest = min(lowest, min(x / center))
        print(
            "Pooled step, new cuts, minimum slack", step, len(gaps), lowest, flush=True
        )
        if lowest > 2e-9:
            return x
        recent.append(x)
        recent = recent[-24:]
        for length in (3, 8, 24):
            if len(recent) >= length:
                mean = np.mean(recent[-length:], axis=0)
                if min(mean) > 0 and cuts(matrix, cones, mean, -1)[-1] > 2e-9:
                    return mean

        small = np.flatnonzero(x < 0.02 * center)
        if len(small):
            positivity = np.zeros((len(small), len(x)))
            positivity[np.arange(len(small)), small] = 1
            H = np.vstack([H, positivity]) if len(H) else positivity
            gaps = np.r_[gaps, 0.04 * center[small] - x[small]]
        # Each cut is fixed in the affine space through the original center.
        # Measure the smallest correction in coordinates scaled by host weight.
        U = H * scale
        V = U - (F.T @ lu.solve(F @ U.T)).T
        norms = np.maximum(np.linalg.norm(V, axis=1), 1e-30)
        rhs = (gaps + H @ (x - center)) / norms
        constraints.append((V / norms[:, None], rhs))
        P = np.vstack([v for v, _ in constraints])
        values = np.concatenate([b for _, b in constraints])
        unit = max(np.max(abs(values)), 1e-18)
        gram = P @ P.T
        size = len(values)
        # This is the dual of the minimum-norm projection onto the halfspaces.
        sol = clarabel.DefaultSolver(
            sparse.csc_matrix(np.triu(gram)),
            -values / unit,
            -sparse.eye(size, format="csc"),
            np.zeros(size),
            [clarabel.NonnegativeConeT(size)],
            settings,
        ).solve()
        if "Infeasible" in str(sol.status):
            raise ValueError("supporting cuts did not give a finite correction")
        weights = np.maximum(sol.x, 0)
        if size > 500:
            keep = (weights > 1e-8) | (values / unit - gram @ weights > -1e-8)
            constraints = [(P[keep], values[keep])]
        x = balance(center + scale * (weights @ P) * unit)
    raise ValueError("no strict point after pooled correction")


def correct(solution, threshold, selection, pooled=False):
    hosts, grams, linear = load_tables(CACHE / "tables", False)
    if solution["hosts"].tolist() != hosts:
        raise ValueError("expected all six-host probabilities in canonical order")
    A, _, cones = model(
        hosts, grams, linear, threshold, gram_basis=restricted_basis(threshold)
    )
    n = len(hosts)
    end = 1 + n + cones[2].dim
    E = sparse.vstack([A[:1], A[1 + n : end]]).tocsr()
    _, R, piv = linalg.qr((E @ E.T).toarray(), mode="economic", pivoting=True)
    keep = np.sort(piv[abs(np.diag(R)) > 1e-9])
    E = E[keep].tocsr()
    target = (keep == 0).astype(float)
    matrices, extra, _ = product_cones(threshold, hosts, selection)
    matrix = -sparse.vstack([A[end:], *matrices]).tocsr()
    x = solution["x"].copy()
    scale = np.maximum(x, 1e-14 if pooled else 1e-15) ** (0.85 if pooled else 0.8)
    F = E.multiply(scale).tocsr()
    lu = splu((F @ F.T).tocsc())

    def balance(values):
        return values - scale * (F.T @ lu.solve(E @ values - target))

    x = balance(x)
    if np.min(x) <= 0:
        raise ValueError("affine projection left the positive simplex")
    if pooled:
        return hosts, pooled_correction(
            matrix, cones[3:] + extra, x, scale, F, lu, balance
        )
    for step in range(30):
        H, gaps, lowest = cuts(matrix, cones[3:] + extra, x, 5e-8)
        print(
            "Step, small cone directions, minimum normalized slack",
            step,
            len(gaps),
            lowest,
            flush=True,
        )
        if lowest > 1e-9:
            return hosts, x
        U = H * scale
        V = U - (F.T @ lu.solve(F @ U.T)).T
        norm = np.maximum(np.linalg.norm(V, axis=1), 1e-30)
        V /= norm[:, None]
        gaps /= norm
        gram = V @ V.T

        def objective(y):
            product = gram @ y
            return 0.5 * (y @ product) - gaps @ y, product - gaps

        solution = minimize(
            objective,
            np.zeros(len(gaps)),
            jac=True,
            method="L-BFGS-B",
            bounds=[(0, None)] * len(gaps),
            options=dict(ftol=1e-23, gtol=1e-13, maxiter=2000, maxcor=25),
        )
        delta = (solution.x @ V) * scale
        rate = min(1.0, 0.7 / max(1e-30, np.max(-delta / x)))
        for _ in range(16):
            trial = x + rate * delta
            _, _, quality = cuts(matrix, cones[3:] + extra, trial, 5e-8)
            if quality > lowest:
                x = trial
                break
            rate *= 0.5
        else:
            raise ValueError("could not improve the cone slack")
        x = balance(x)
    raise ValueError("no strictly feasible numerical distribution after repair")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solution", type=Path)
    parser.add_argument("threshold", type=Fraction)
    parser.add_argument("selection", choices=["single", "all"])
    parser.add_argument("output", type=Path)
    parser.add_argument(
        "--pooled",
        action="store_true",
        help="keep preceding eigenvector cuts near the feasibility boundary",
    )
    args = parser.parse_args()
    with np.load(args.solution) as solution:
        hosts, x = correct(solution, float(args.threshold), args.selection, args.pooled)
    np.savez(args.output, hosts=hosts, x=x)
