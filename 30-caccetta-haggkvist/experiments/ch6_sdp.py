"""Direct Clarabel model of the six-position flag and neighborhood inequalities."""

import argparse
from collections import defaultdict
from pathlib import Path

import clarabel
import numpy as np
from scipy import sparse

from ch_check import digits, encode

CACHE = Path(__file__).resolve().parents[1] / "lean/.lake/ch6"


def circle_face(h):
    """Necessary on positive-density samples from the regular 1/3-circle limit."""
    a = digits(h, 6)
    for i in range(6):
        for j in range(i):
            if a[i][j]:
                continue
            for k in range(6):
                if k != i and k != j and a[i][k] == a[j][k]:
                    return False
    return True


def load_tables(path, face):
    hosts = []
    grams = defaultdict(list)
    linear = []
    accept = False
    with path.open() as f:
        for line in f:
            tag, *fields = line.split()
            if tag == "H":
                h = int(fields[0])
                accept = not face or circle_face(h)
                if accept:
                    hosts.append(h)
            elif accept:
                i = len(hosts) - 1
                if tag == "G":
                    r, t, a, b, n = map(int, fields)
                    grams[r, t].append((a, b, i, n))
                elif tag == "L":
                    k, t, m, a, b = map(int, fields)
                    linear.append(((k, t, m), i, a, b))
                else:
                    raise ValueError(line)
    return hosts, grams, linear


def swap_pair(f):
    g = digits(f, 4)
    return min(encode(g, v) for v in [(1, 0, 2, 3), (1, 0, 3, 2)])


def basis(key, flags):
    if key != (2, 0):
        return [{a: (i, 1) for i, a in enumerate(flags)}]
    # With the root interchange, all mixed even/odd moments vanish.
    even, odd = {}, {}
    size = 0
    for a in flags:
        if a in even:
            continue
        b = swap_pair(a)
        i = max((j for j, _ in even.values()), default=-1) + 1
        even[a] = even[b] = i, 1
        if a != b:
            odd[a], odd[b] = (size, 1), (size, -1)
            size += 1
    return [even, odd]


def model(hosts, grams, linear, c, *, regular=True, gram_basis=basis):
    count = len(hosts)
    blocks = []
    cones = []

    def add(matrix, cone):
        blocks.append(matrix)
        cones.append(cone)

    add(sparse.csc_matrix(np.ones((1, count))), clarabel.ZeroConeT(1))
    add(-sparse.eye(count, format="csc"), clarabel.NonnegativeConeT(count))
    rows = {key: i for i, key in enumerate(sorted({row[0] for row in linear}))}
    coords = [(rows[key], j, a - c * b) for key, j, a, b in linear]
    i, j, v = zip(*coords)
    mat = sparse.coo_matrix((v, (i, j)), shape=(len(rows), count)).tocsc()
    degree = sum(k == 0 for k, _, _ in rows)
    if regular:
        add(-mat[:degree], clarabel.ZeroConeT(degree))
        add(-mat[degree:], clarabel.NonnegativeConeT(len(rows) - degree))
    else:
        add(-mat, clarabel.NonnegativeConeT(len(rows)))
    dims = []
    for key, entries in sorted(grams.items()):
        flags = sorted({x for a, b, _, _ in entries for x in (a, b)})
        for transform in gram_basis(key, flags):
            if not transform:
                continue
            dim = 1 + max(x for x, _ in transform.values())
            size = dim * (dim + 1) // 2
            coords = []
            for a, b, j, v in entries:
                if a not in transform or b not in transform:
                    continue
                x, s = transform[a]
                y, t = transform[b]
                x, y = sorted((x, y))
                # The table stores the combined count of both orders.
                # svec multiplies an off-diagonal entry by sqrt(2).
                coords.append(
                    (y * (y + 1) // 2 + x, j, v * s * t / (2**0.5 if x != y else 1))
                )
            i, j, v = zip(*coords)
            mat = sparse.coo_matrix((v, (i, j)), shape=(size, count)).tocsc()
            add(-mat, clarabel.PSDTriangleConeT(dim))
            dims.append(dim)
    print(
        f"{count} hosts, {degree} degree {'equalities' if regular else 'inequalities'}, {len(rows) - degree} witnessed inequalities, Gram sizes {dims}", flush=True
    )
    A = sparse.vstack(blocks, format="csc")
    b = np.zeros(A.shape[0])
    b[0] = 1
    return A, b, cones


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("c", type=float)
    parser.add_argument("--minimum-degree", action="store_true", help="use the original lower-bound degree rows")
    parser.add_argument("--face", action="store_true")
    parser.add_argument("--tables", type=Path, default=CACHE / "tables")
    parser.add_argument("--iterations", type=int, default=100)
    args = parser.parse_args()
    hosts, grams, linear = load_tables(args.tables, args.face)
    A, b, cones = model(hosts, grams, linear, args.c, regular=not args.minimum_degree)
    settings = clarabel.DefaultSettings()
    settings.direct_solve_method = "faer"
    settings.max_threads = 4
    settings.max_iter = args.iterations
    settings.tol_feas = settings.tol_infeas_abs = 1e-10
    count = len(hosts)
    sol = clarabel.DefaultSolver(
        sparse.csc_matrix((count, count)), np.zeros(count), A, b, cones, settings
    ).solve()
    print(sol.status, "primal residual", sol.r_prim, "dual residual", sol.r_dual)
    run = f"{'' if args.minimum_degree else 'regular-'}{'face' if args.face else 'full'}-{args.c}"
    np.savez(CACHE / f"{run}.npz", x=sol.x, z=sol.z, hosts=hosts)
