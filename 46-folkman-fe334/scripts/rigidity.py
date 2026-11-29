"""Balance a punctured L(785,53) over its five vertex classes, then test its gap."""

import argparse
import numpy as np
from scipy import sparse
from scipy.sparse.linalg import eigsh, lsmr
from candidates import graph


def puncture(deleted):
    ns = graph("785")
    E = {
        (u, v): 0
        for u in range(785)
        if u not in deleted
        for v in sorted(ns[u])
        if v > u and v not in deleted
    }
    E = {e: i for i, e in enumerate(E)}
    ids, types = [], []
    for (u, v), uv in E.items():
        for z in ns[u] & ns[v]:
            if z <= v or z in deleted:
                continue
            ids.append((uv, E[u, z], E[v, z]))
            types.append((z % 5, v % 5, u % 5))
    edge_ids = np.array(ids).T
    class_ids = np.array(types).T
    # Replace each third color by its rank among the three available on that edge.
    endpoints = np.array(list(E)) % 5
    for i in range(3):
        a, b = endpoints[edge_ids[i]].T
        c = class_ids[i].copy()
        class_ids[i] = c - (a < c) - (b < c)
    m = len(E)
    t = edge_ids.shape[1]
    J = np.tile(np.arange(t), 3)
    counts = sparse.csr_matrix(
        (np.ones(3 * t), (3 * edge_ids.ravel() + class_ids.ravel(), J)),
        shape=(3 * m, t),
    )
    A = counts[::3] - counts[1::3]
    D = counts[2::3] - counts[1::3]
    A = sparse.vstack([A, D], format="csr")
    B = sparse.csr_matrix((np.ones(3 * t), (edge_ids.ravel(), J)), shape=(m, t))
    ones = np.ones(t)
    w = ones - lsmr(A, A @ ones, atol=1e-10, btol=1e-10, maxiter=100)[0]
    print(
        "weights", min(w), max(w), "balance residual", np.max(np.abs(A @ w)), flush=True
    )
    Q = (B.multiply(w) @ B.T - sparse.diags((B @ w) / 3)).tocsr()
    ev = eigsh(
        Q,
        k=8,
        which="SA",
        return_eigenvectors=False,
        tol=1e-7,
        v0=np.random.default_rng(42).normal(size=m),
    )
    print(
        "deleted", sorted(deleted), "eight lowest eigenvalues", np.sort(ev), flush=True
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("delete", nargs="*", type=int)
    puncture(set(p.parse_args().delete))
