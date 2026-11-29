"""Check graph orbits and apex paths; measure one trial weight assignment at k=0."""

import numpy as np
from scipy import sparse
from scipy.sparse.linalg import LinearOperator, eigsh, lsmr

from apex_paths import find
from fiber import orbits, kernel_signs


def scout(order, separation):
    es, ids, _, classes = orbits(order, separation, audit=True)
    m, t = len(es), len(ids)
    counts = np.bincount((3 * ids + classes).ravel(), minlength=3 * m).reshape(-1, 3)
    missing = int(np.any(counts == 0, axis=1).sum())
    triangles = np.repeat(np.arange(t), 3)
    J = sparse.csr_matrix(
        (np.ones(3 * t), ((3 * ids + classes).ravel(), triangles)), shape=(3 * m, t)
    )
    D = sparse.vstack([J[::3] - J[1::3], J[2::3] - J[1::3]], format="csr")
    w = np.ones(t) - lsmr(D, D @ np.ones(t), atol=1e-12, btol=1e-12)[0]
    B = sparse.csr_matrix((np.ones(3 * t), (triangles, ids.ravel())), shape=(t, m))
    H = 3 * B.T @ B.multiply(w[:, None]) - sparse.diags(B.T @ w)
    V = kernel_signs(es)
    V = (V.mean(axis=1) if order in (591, 656) else V[:, 0, :]).astype(float)
    M = LinearOperator((m, m), matvec=lambda x: H @ x + V.T @ (V @ x) / m, dtype=float)
    trial = eigsh(
        M,
        k=1,
        which="SA",
        return_eigenvectors=False,
        tol=1e-7,
        v0=np.random.default_rng(83).normal(size=m),
    )[0]
    shift, nb, (_, paths) = find(order, separation)
    print(
        order,
        separation,
        m,
        t,
        missing,
        shift,
        len(nb),
        len(paths),
        round(trial, 6),
        flush=True,
    )


if __name__ == "__main__":
    for n in (591, 604, 617, 630, 643, 656):
        scout(n, 4 if n == 591 else 6)
