"""Fit a rational primal distribution on a chosen support for the seven-vertex SDP."""

import argparse
from fractions import Fraction
import json
from math import lcm
from pathlib import Path
import subprocess

import numpy as np
from scipy import sparse
from scipy.linalg import qr
from scipy.sparse.csgraph import connected_components


def equalities(degrees, conditional=None):
    count = degrees.shape[0]
    E = np.vstack([np.ones(count, dtype=int), degrees.toarray().T])
    exact = E
    if conditional is not None:
        counts, frequency, value = conditional
        exact = np.vstack(
            [E, (value.denominator * counts - value.numerator * frequency).toarray().T]
        )
        E = np.vstack([E, (counts - float(value) * frequency).toarray().T])
    _, r, p = qr(E.T, pivoting=True, mode="economic")
    constraints = np.sort(p[abs(np.diag(r)) > 1e-7])
    E = E[constraints]
    rhs = (constraints == 0).astype(int)
    _, _, p = qr(E, pivoting=True, mode="economic")
    dependent, free = p[: len(E)], p[len(E) :]
    base = np.zeros(count)
    base[dependent] = np.linalg.solve(E[:, dependent], rhs)
    Z = np.zeros((count, len(free)))
    Z[free] = np.eye(len(free))
    Z[dependent] = -np.linalg.solve(E[:, dependent], E[:, free])
    return exact[constraints], rhs, dependent, free, np.column_stack([base, Z])


def write_problem(path, rows, matrices):
    dim = rows.shape[1]
    sizes = [m.shape[1] for m in matrices]
    with path.open("w") as out:
        print(dim, len(sizes) + 1, sep="\n", file=out)
        print(*sizes, -len(rows), file=out)
        print(*([0] * (dim - 1)), -1, file=out)
        for b, matrix in enumerate(matrices, 1):
            for i, part in enumerate(matrix):
                a, c = np.nonzero(np.triu(part))
                for j, k in zip(a, c, strict=True):
                    print(
                        i, b, j + 1, k + 1, (-1 if i == 0 else 1) * part[j, k], file=out
                    )
            for j in range(sizes[b - 1]):
                print(dim, b, j + 1, j + 1, -1, file=out)
        b = len(sizes) + 1
        for j, row in enumerate(rows, 1):
            for i in np.flatnonzero(row):
                print(i, b, j, j, (-1 if i == 0 else 1) * row[i], file=out)
            print(dim, b, j, j, -1, file=out)


def rational_point(E, rhs, dependent, free, values):
    w = [Fraction(0) for _ in range(E.shape[1])]
    D = 10**19
    for i, x in zip(free, values, strict=True):
        w[i] = Fraction(round(Fraction.from_float(float(x)) * D), D)
    aug = [
        [Fraction(int(row[i])) for i in dependent]
        + [int(t) - sum(int(row[i]) * w[i] for i in free)]
        for t, row in zip(rhs, E, strict=True)
    ]
    for k in range(len(aug)):
        j = next(j for j in range(k, len(aug)) if aug[j][k])
        aug[k], aug[j] = aug[j], aug[k]
        pivot = aug[k][k]
        aug[k] = [x / pivot for x in aug[k]]
        for i in range(len(aug)):
            if i != k and aug[i][k]:
                coeff = aug[i][k]
                aug[i] = [b - coeff * a for a, b in zip(aug[k], aug[i], strict=True)]
    for i, row in zip(dependent, aug, strict=True):
        w[i] = row[-1]
    D = lcm(*(v.denominator for v in w))
    numerators = [int(v * D) for v in w]
    assert min(numerators) > 0 and sum(numerators) == D
    return D, numerators


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for k in ("catalog", "tables", "support", "csdp", "work", "output"):
        p.add_argument(k, type=Path)
    p.add_argument("--trial", type=Fraction, default=Fraction("0.28665"))
    p.add_argument(
        "--constant-degree",
        action="store_true",
        help="require every supported five-root conditional degree to equal the trial",
    )
    args = p.parse_args()
    catalog = [
        int(m)
        for n, m in map(str.split, args.catalog.read_text().splitlines())
        if n == "7"
    ]
    support = [m for m, _ in json.loads(args.support.read_text())["hosts"]]
    pos = {m: i for i, m in enumerate(catalog)}
    selected = np.array([pos[m] for m in support])

    def load(k):
        return sparse.load_npz(args.tables / (k + ".npz")).tocsr()[selected]

    trial = float(args.trial)
    counts, frequency = load("degreefloor"), load("degreeweight")
    conditional = (counts, frequency, args.trial) if args.constant_degree else None
    E, rhs, dep, free, basis = equalities(load("degrees"), conditional)
    subset_trial = 2 / 7 if args.constant_degree else trial
    d = np.array([m.bit_count() / 35 for m in support])
    lin = (
        []
        if args.constant_degree
        else [counts - trial * frequency, 0.28688849 * frequency - counts]
    )
    lin.extend(load(n) for n in ("local11-2", "local12-3", "local11-1-1"))
    lin.extend(
        subset_trial * load(f"subsetsize{i}") - load(f"subsetedges{i}")
        for i in (1, 2, 3)
    )
    C = sparse.hstack(lin).T.tocsr()
    C = C[C.min(axis=1).toarray().ravel() < 0].toarray()
    C = np.unique(C / abs(C).max(axis=1)[:, None], axis=0)
    linear = (
        [np.eye(len(d)), C]
        if args.constant_degree
        else [np.eye(len(d)), d[None, :] - trial - 1e-6, C]
    )
    C = np.vstack(linear)
    rows = C @ basis
    rows = rows[np.max(abs(rows), axis=1) > 1e-9]
    rows /= np.max(abs(rows), axis=1)[:, None]
    rows[abs(rows) < 1e-11] = 0
    rows = np.unique(np.round(rows, 13), axis=0)
    matrices = []
    for tag in ("gram1", "gram3", "gram5", "curvature4", "subsetGram"):
        if tag == "subsetGram":
            A = subset_trial * load("subsetGramSize") - load("subsetGramEdges")
            sizes = [2]
        else:
            A = load(tag)
            sizes = np.loadtxt(args.tables / (tag + ".dims"), dtype=int, ndmin=1)
        off = 0
        for k in sizes:
            tab = A[:, off : off + k * k].tocsr()
            off += k * k
            live = np.asarray(abs(tab).sum(axis=0)).reshape(k, k) > 0
            has = np.flatnonzero(np.diag(live))
            if not len(has):
                continue
            n, cc = connected_components(
                sparse.csr_matrix(live[has][:, has]), directed=False
            )
            for part in range(n):
                ids = has[cc == part]
                b = len(ids)
                mat = tab[:, (ids[:, None] * k + ids).ravel()]
                mat = (mat.T @ basis).T.reshape(-1, b, b)
                # Only the numerical search drops common kernels. Verify every full block exactly.
                prod = np.einsum("ijk,ijl->kl", mat, mat, optimize=True)
                _, r, pivots = qr(prod, pivoting=True)
                keep = np.sort(
                    pivots[abs(np.diag(r)) > 1e-11 * max(1.0, np.max(abs(r)))]
                )
                if not len(keep):
                    continue
                mat = mat[:, keep][:, :, keep]
                mat /= np.max(abs(mat))
                mat[abs(mat) < 1e-11] = 0
                matrices.append(mat)
    args.work.mkdir(parents=True, exist_ok=True)
    write_problem(args.work / "problem.dat-s", rows, matrices)
    (args.work / "param.csdp").write_text("perturbobj=0\nmaxiter=160\n")
    with (args.work / "solver.log").open("w") as log:
        cp = subprocess.run(
            [args.csdp.resolve(), "problem.dat-s", "solution"],
            cwd=args.work,
            stdout=log,
            stderr=subprocess.STDOUT,
        )
    if cp.returncode not in (0, 3):
        raise RuntimeError(f"CSDP returned {cp.returncode}")
    with (args.work / "solution").open() as sol:
        answer = np.fromstring(sol.readline(), sep=" ")
    mass, weights = rational_point(E, rhs, dep, free, answer[:-1])
    density = Fraction(
        sum(m.bit_count() * w for m, w in zip(support, weights, strict=True)), 35 * mass
    )
    result = dict(
        trial=[573, 2000],
        degree_ceiling=[28688849, 10**8],
        mass=mass,
        density=[density.numerator, density.denominator],
        hosts=list(zip(support, weights, strict=True)),
    )
    if args.constant_degree:
        assert density == args.trial
        result["constant_degree"] = True
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(f"Proposed exact density {density}. Run k4m_primal_verify.py on the output.")


if __name__ == "__main__":
    main()
