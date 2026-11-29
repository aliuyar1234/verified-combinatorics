"""Full-host feasibility with witnessed products and weighted Gram blocks."""

import argparse
from itertools import permutations
from fractions import Fraction

import clarabel
import numpy as np
from scipy import linalg, sparse

from ch6_reduced import restricted_basis
from ch6_sdp import CACHE, load_tables, model
from ch_check import digits, encode, flag


def load_products():
    manifest = [
        list(map(int, line.split()))
        for line in (CACHE / "products.txt").read_text().splitlines()
    ]
    data = np.fromfile(CACHE / "products.bin", dtype=np.uint16).reshape(-1, 6)
    data = data[np.argsort(data[:, 1], kind="stable")]
    offsets = np.searchsorted(data[:, 1], np.arange(len(manifest) + 1))
    return [
        (meta, data[start:end])
        for meta, start, end in zip(manifest, offsets[:-1], offsets[1:], strict=True)
    ]


def identity_basis(key, flags):
    return [{a: (i, 1) for i, a in enumerate(flags)}]


def stabilizer_basis(r, t, s, parents):
    graph = digits(t, r)
    for perm in permutations(range(r)):
        if (
            perm == tuple(range(r))
            or any(perm[perm[i]] != i for i in range(r))
            or encode(graph, perm) != t
        ):
            continue
        images = sorted(
            sum(1 << perm[i] for i in range(r) if mask >> i & 1) for mask in parents
        )
        if images != parents:
            continue

        def split_basis(key, flags):
            even, odd = {}, {}
            ne = no = 0
            order = perm + tuple(range(r, r + s))
            for a in flags:
                if a in even:
                    continue
                b = flag(encode(digits(a, r + s), order), r + s, r)
                even[a] = even[b] = (ne, 1)
                ne += 1
                if a != b:
                    odd[a], odd[b] = (no, 1), (no, -1)
                    no += 1
            return [even, odd]

        return split_basis
    return identity_basis


def product_cones(c, hosts, selection, *, split=False):
    matrices, cones, layout = [], [], []
    for meta, data in load_products():
        bid, r, t, k, s, *parents = meta
        if selection == "single" and k != 1:
            continue
        host, _, a, b, allowed, count = data.T
        values = count * (1 - c) ** allowed * (-c) ** (k - allowed)
        if s:
            flags = np.union1d(a, b).tolist()
            basis = stabilizer_basis(r, t, s, parents) if split else identity_basis
            transforms = restricted_basis(c, extension_size=s, initial_basis=basis)(
                (r, t), flags
            )
        else:
            transforms = [{}]
        for transform in transforms:
            if s:
                if not transform:
                    continue
                indices = np.full(max(flags) + 1, -1, dtype=int)
                signs = np.zeros_like(indices)
                for f, (index, sign) in transform.items():
                    indices[f], signs[f] = index, sign
                x, y = indices[a], indices[b]
                keep = (x >= 0) & (y >= 0)
                small, large = (
                    np.minimum(x[keep], y[keep]),
                    np.maximum(x[keep], y[keep]),
                )
                col = host[keep]
                entries = (
                    values[keep]
                    * signs[a[keep]]
                    * signs[b[keep]]
                    / np.where(small == large, 1, np.sqrt(2.0))
                )
                rows = large * (large + 1) // 2 + small
                dim = int(indices.max()) + 1
                nrows = dim * (dim + 1) // 2
                cone = clarabel.PSDTriangleConeT(dim)
            else:
                col, rows, entries = host, np.zeros(len(host), dtype=int), values
                nrows = 1
                cone = clarabel.NonnegativeConeT(1)
            mat = sparse.coo_matrix(
                (-entries, (rows, col)), shape=(nrows, len(hosts))
            ).tocsc()
            matrices.append(mat)
            cones.append(cone)
            layout.append((meta, transform))
    return matrices, cones, layout


def union_matrix(c, hosts):
    h, t, m, allowed, outside = np.loadtxt(CACHE / "union.txt", dtype=np.int64).T
    keys, rows = np.unique(32 * t + m, return_inverse=True)
    cols = np.searchsorted(hosts, h)
    if not np.all(np.asarray(hosts)[cols] == h):
        raise ValueError("union table has an unknown host")
    M = sparse.coo_matrix(
        (c * outside - allowed, (rows, cols)), shape=(len(keys), len(hosts))
    ).tocsc()
    return M, [divmod(int(key), 32) for key in keys]


def solve(c, selection, threads, split, union):
    hosts, grams, linear = load_tables(CACHE / "tables", False)
    A, b, cones = model(hosts, grams, linear, c, gram_basis=restricted_basis(c))
    n = len(hosts)
    start = n + 1
    end = start + cones[2].dim
    degree = A[start:end]
    _, R, pivots = linalg.qr(
        (degree @ degree.T).toarray(), mode="economic", pivoting=True
    )
    keep = np.sort(pivots[abs(np.diag(R)) > 1e-9])
    indices = np.r_[np.arange(start), start + keep, np.arange(end, A.shape[0])]
    cones[2] = clarabel.ZeroConeT(len(keep))
    mats, extra, _ = product_cones(c, hosts, selection, split=split)
    if union:
        M, _ = union_matrix(c, hosts)
        mats.append(M)
        extra.append(clarabel.NonnegativeConeT(M.shape[0]))
    A = sparse.vstack([A[indices], *mats], format="csc")
    b = np.r_[b[indices], np.zeros(sum(m.shape[0] for m in mats))]
    settings = clarabel.DefaultSettings()
    settings.direct_solve_method = "faer"
    settings.max_threads = threads
    settings.max_iter = 100
    solver = clarabel.DefaultSolver(
        sparse.csc_matrix((n, n)), np.zeros(n), A, b, cones + extra, settings
    )
    solver.set_termination_callback(
        lambda info: info.ktratio > 500 and info.res_dual < 1e-10
    )
    sol = solver.solve()
    print(c, selection, sol.status, sol.r_prim, sol.r_dual, flush=True)
    np.savez(
        CACHE
        / f"products-{selection}{'-split' if split else ''}{'-union' if union else ''}-{c}.npz",
        x=sol.x,
        z=sol.z,
        hosts=hosts,
        keep=keep,
        split=split,
        union=union,
        threshold=c,
        status=str(sol.status),
        primal_residual=sol.r_prim,
        dual_residual=sol.r_dual,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("threshold", type=Fraction)
    parser.add_argument("selection", choices=["single", "all"])
    parser.add_argument("--threads", type=int, default=4)
    parser.add_argument(
        "--split",
        action="store_true",
        help="split weighted Gram blocks by a root transposition fixing the multiset of parent masks",
    )
    parser.add_argument(
        "--union",
        action="store_true",
        help="add five-root source-containing union rows from union.txt",
    )
    args = parser.parse_args()
    solve(float(args.threshold), args.selection, args.threads, args.split, args.union)
