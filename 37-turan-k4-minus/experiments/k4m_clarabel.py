"""Refit the selected terms on every host with a centered, scaled Clarabel LP."""

from argparse import ArgumentParser
from pathlib import Path
import json
import clarabel
import numpy as np
from scipy import sparse
from scipy.linalg import qr

p = ArgumentParser()
for tag in ("hosts", "tables", "published", "record", "out"):
    p.add_argument(tag, type=Path)
args = p.parse_args()
cert = json.loads(args.record.read_text())
c = cert["p"] / cert["q"]
density = np.array(
    [
        int(v).bit_count() / 35
        for n, v in map(str.split, args.hosts.read_text().splitlines())
        if n == "7"
    ]
)
pub = np.load(args.published).astype(float) / (5040 * 10**14)


def col(name, i):
    return (
        sparse.load_npz(args.tables / (name + ".npz")).getcol(i).toarray().ravel()
        / 5040
    )


columns = list(pub.T)
baseline = np.array(cert["block_weights"]) / cert["weight_denominator"]
shift = list(baseline)
positive = [True] * 14
for r in cert["root_rows"]:
    kind = r["kind"]
    tag = "degreefloor" if kind == "floor" else kind
    keys = np.loadtxt(args.tables / (tag + ".labels"), dtype=int).tolist()
    i = keys.index(r["colex_mask"])
    v = col(tag, i)
    if kind == "floor":
        v -= c * col("degreeweight", i)
    columns.append(v)
    shift.append(r["weight"] / cert["weight_denominator"])
    positive.append(kind != "degrees")
M = np.stack(columns, axis=1)
shift = np.array(shift)
positive = np.array(positive)
free = np.flatnonzero(~positive)
_, R, pivot = qr(M[:, free], mode="economic", pivoting=True)
keep_free = free[pivot[np.abs(np.diag(R)) > 1e-10]]
keep = np.sort(np.r_[np.flatnonzero(positive), keep_free])
# Keep the starting value in the offset even for dependent directions.
M0 = M[:, keep]
norm = np.max(abs(M0), axis=0)
assert np.all(norm > 0)
A = M0 / norm
raw = density + M @ shift
scale = 1e7
upper = np.column_stack([-np.ones(len(A)), A])
idx = np.flatnonzero(positive[keep])
cone = np.zeros((len(idx), len(keep) + 1))
cone[np.arange(len(idx)), idx + 1] = -1
A = sparse.csc_matrix(np.vstack([upper, cone]))
b = np.r_[(c - raw) * scale, shift[keep][idx] * norm[idx] * scale]
cost = np.r_[1.0, np.zeros(len(keep))]
opt = clarabel.DefaultSettings()
opt.verbose = False
sol = clarabel.DefaultSolver(
    sparse.csc_matrix((len(cost), len(cost))),
    cost,
    A,
    b,
    [clarabel.NonnegativeConeT(len(b))],
    opt,
).solve()
print("status", sol.status, "signed rank", len(keep_free), "of", len(free))
if str(sol.status) not in ("Solved", "AlmostSolved"):
    raise RuntimeError(str(sol.status))
fitted = shift.copy()
fitted[keep] += np.asarray(sol.x[1:]) / (scale * norm)
print("largest unrounded host score", max(density + M @ fitted))
newscale = 10**13
weights = [round(float(x) * newscale) for x in fitted]
assert all(w >= 0 for w, nonneg in zip(weights, positive) if nonneg)
cert["block_weights"] = weights[:14]
for r, w in zip(cert["root_rows"], weights[14:], strict=True):
    r["weight"] = w
cert["weight_denominator"] = newscale
args.out.write_text(json.dumps(cert, indent=2) + "\n")
