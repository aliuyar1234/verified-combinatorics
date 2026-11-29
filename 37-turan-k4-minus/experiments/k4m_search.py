"""Outer approximation to the host-distribution SDP using sampled eigenvector cuts."""

import argparse
from pathlib import Path
import numpy as np
import scipy.sparse as sp
from scipy.linalg import qr
from scipy.optimize import linprog

parser = argparse.ArgumentParser()
parser.add_argument("hosts", type=Path)
parser.add_argument("tables", type=Path)
parser.add_argument("--level", type=int, choices=range(1, 5), default=4)
parser.add_argument("--target", type=float, default=0.28688)
parser.add_argument("--iterations", type=int, default=100)
parser.add_argument("--snapshot", type=Path)
parser.add_argument(
    "--seed", type=Path, help="start with the 14 published Gram directions"
)
args = parser.parse_args()
hosts = [
    int(v) for n, v in map(str.split, args.hosts.read_text().splitlines()) if n == "7"
]
density = np.array([h.bit_count() / 35 for h in hosts])


def table(s):
    return sp.load_npz(args.tables / (s + ".npz")).astype(float)


def units(mat):
    norm = abs(mat).max(axis=1).toarray().ravel()
    return mat.multiply((1 / np.maximum(norm, 1e-14))[:, None]).tocsr()


def independent(mat):
    _, R, piv = qr((mat @ mat.T).toarray(), pivoting=True)
    return mat[np.sort(piv[abs(np.diag(R)) > 1e-8])]


eq = sp.csr_matrix(np.ones((1, len(hosts))))
if args.level >= 2:
    eq = sp.vstack([eq, independent(units(table("degrees").T))], format="csr")
rhs = np.zeros(eq.shape[0])
rhs[0] = 1
ineq = []
if args.level >= 2:
    ineq.append(table("degreefloor") - args.target * table("degreeweight"))
    ineq.append(0.28688849 * table("degreeweight") - table("degreefloor"))
if args.level >= 3:
    for key in ("local11-2", "local12-3", "local11-1-1"):
        ineq.append(table(key))
if args.level >= 4:
    for i in (1, 2, 3):
        ineq.append(
            args.target * table("subsetsize" + str(i)) - table("subsetedges" + str(i))
        )
linear = units(sp.hstack(ineq).T) if ineq else sp.csr_matrix((0, len(hosts)))
names = ["gram1", "gram3", "gram5"] + (["curvature4"] if args.level >= 3 else [])
blocks = []
for name in names:
    mat = table(name).tocsc()
    offset = 0
    for size in np.loadtxt(args.tables / (name + ".dims"), dtype=int, ndmin=1):
        block = mat[:, offset : offset + size * size].tocsr()
        scale = abs(block).max()
        if scale:
            blocks.append((size, block / scale))
        offset += size * size
active = set()
cuts = (
    sp.csr_matrix(np.load(args.seed).T / (5040 * 1e14))
    if args.seed
    else sp.csr_matrix((0, len(hosts)))
)
baseline = cuts.shape[0]
fixed = density + np.asarray(cuts.sum(axis=0)).ravel()
pool = set(np.argsort(fixed)[-900:])
age = np.zeros(baseline, dtype=int)
# If the counterexample density exceeds the target, the 5-root degree
# lower bound applies. The subset cap additionally uses weighted induction.
for it in range(args.iterations):
    act_before = sorted(active)
    ub = sp.vstack([linear[act_before], cuts], format="csc")
    chosen = np.array(sorted(pool))
    # A zero-moment dummy column keeps the restricted master feasible.
    ee = sp.hstack([eq[:, chosen], sp.csc_matrix(rhs[:, None])])
    uu = sp.hstack([-ub[:, chosen], sp.csc_matrix((ub.shape[0], 1))])
    sol = linprog(
        -np.r_[density[chosen], 0.28],
        A_eq=ee,
        b_eq=rhs,
        A_ub=uu,
        b_ub=np.zeros(ub.shape[0]),
        method="highs",
    )
    if not sol.success:
        raise RuntimeError(sol.message)
    x = np.zeros(len(hosts))
    x[chosen] = sol.x[:-1]
    scores = (
        density + ub.T @ (-sol.ineqlin.marginals) + eq[1:].T @ sol.eqlin.marginals[1:]
    )
    pool.update(np.argsort(scores)[-40:])
    print("global", scores.max(), "restricted", len(pool), flush=True)
    print(
        it,
        "restricted objective",
        round(-sol.fun, 10),
        "support",
        sum(x > 1e-9),
        "cuts",
        ub.shape[0],
        flush=True,
    )
    if args.snapshot:
        np.savez(args.snapshot, x=x, objective=-sol.fun, iteration=it)
    if scores.max() < args.target:
        break
    violation = linear @ x
    active.update(
        np.argsort(violation)[:64][violation[np.argsort(violation)[:64]] < -1e-9]
    )
    # A PSD matrix has nonnegative quadratic form on each eigenvector.
    rows = []
    for size, block in blocks:
        moment = (block.T @ x).reshape(size, size)
        values, vectors = np.linalg.eigh((moment + moment.T) / 2)
        for vec in vectors[:, values < -1e-8].T[:3]:
            row = block @ np.outer(vec, vec).ravel()
            rows.append(row / np.max(np.abs(row)))
    keep = (
        (np.arange(cuts.shape[0]) < baseline)
        | (sol.ineqlin.marginals[len(act_before) :] < -1e-9)
        | (age >= it - 4)
    )
    cuts = cuts[keep]
    age = age[keep]
    if rows:
        cuts = sp.vstack([cuts, sp.csr_matrix(np.array(rows))], format="csr")
        age = np.r_[age, np.full(len(rows), it)]
    elif np.min(violation, initial=0) >= -1e-9 and scores.max() <= -sol.fun + 1e-9:
        break
