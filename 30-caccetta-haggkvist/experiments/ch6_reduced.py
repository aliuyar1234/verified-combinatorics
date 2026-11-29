"""Search the full host set with fewer Gram columns and degree equations."""

import argparse
from collections import Counter
from itertools import permutations

import clarabel
import numpy as np
from scipy import linalg, sparse

from ch6_sdp import CACHE, basis, load_tables, model
from ch_check import digits, encode


def restricted_basis(c, *, extension_size=None, initial_basis=basis):
    def select(key, flags):
        roots = key[0]
        order = (6 + roots) // 2 if extension_size is None else roots + extension_size
        by_flag = {}
        labels = set()
        for code in flags:
            graph = digits(code, order)
            counts = Counter()
            for tail in permutations(range(roots, order)):
                vertices = tuple(range(roots)) + tail
                parent = encode(graph, vertices[:-1])
                for slot, vertex in enumerate(vertices[:-1]):
                    counts[parent, slot] += float(graph[vertex][vertices[-1]] == 1) - c
            by_flag[code] = counts
            labels.update(counts)
        indices = {label: i for i, label in enumerate(sorted(labels))}
        blocks = []
        for initial in initial_basis(key, flags):
            if not initial:
                continue
            sizes = Counter(i for i, _ in initial.values())
            rows = np.zeros((len(labels), len(sizes)))
            for code, (i, sign) in initial.items():
                for label, value in by_flag[code].items():
                    rows[indices[label], i] += sign * value / sizes[i]
            _, triangular, pivots = linalg.qr(rows, mode="economic", pivoting=True)
            rank = np.count_nonzero(abs(np.diag(triangular)) > 1e-9)
            keep = {column: i for i, column in enumerate(sorted(pivots[rank:]))}
            blocks.append(
                {
                    code: (keep[i], sign)
                    for code, (i, sign) in initial.items()
                    if i in keep
                }
            )
        return blocks

    return select


def solve(c, threads):
    hosts, grams, linear = load_tables(CACHE / "tables", False)
    A, b, cones = model(hosts, grams, linear, c, gram_basis=restricted_basis(c))
    n = len(hosts)
    degree_start = 1 + n
    degree_end = degree_start + cones[2].dim
    degree = A[degree_start:degree_end]
    _, triangular, pivots = linalg.qr(
        (degree @ degree.T).toarray(), mode="economic", pivoting=True
    )
    keep = np.sort(pivots[abs(np.diag(triangular)) > 1e-9])
    indices = np.r_[
        np.arange(degree_start), degree_start + keep, np.arange(degree_end, A.shape[0])
    ]
    cones[2] = clarabel.ZeroConeT(len(keep))
    settings = clarabel.DefaultSettings()
    settings.max_threads = threads
    settings.direct_solve_method = "faer"
    settings.max_iter = 80
    solver = clarabel.DefaultSolver(
        sparse.csc_matrix((n, n)), np.zeros(n), A[indices], b[indices], cones, settings
    )
    solver.set_termination_callback(
        lambda info: info.ktratio > 500 and info.res_dual < 1e-10
    )
    sol = solver.solve()
    print(c, sol.status, sol.r_prim, sol.r_dual)
    np.savez(CACHE / f"reduced-{c}.npz", x=sol.x, z=sol.z, hosts=hosts, keep=keep)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("threshold", type=float)
    parser.add_argument("--threads", type=int, default=2)
    args = parser.parse_args()
    solve(args.threshold, args.threads)
