"""Search affine-invariant triangle weights on an odd cyclic residue graph."""

import argparse
from math import gcd
import numpy as np
from scipy.optimize import linprog


def subgroup(n, s):
    assert gcd(s, n) == 1
    group = {1}
    d = s % n
    while d != 1:
        group.add(d)
        d = d * s % n
    return group


def orbit_blocks(n, s):
    group = subgroup(n, s)
    assert n % 2 and n - 1 in group
    ds = sorted(d for d in group if 2 * d < n)
    idx = {d: i for i, d in enumerate(ds)}
    zs = {z for z in group if (z - 1) % n in group}
    assert all((z - t) % n not in group for z in zs for t in zs)
    # Fourier frequencies in the same multiplicative orbit have identical spectra.
    ks = sorted({min(k * d % n for d in group) for k in range(n)})
    blocks, reps = [], []
    while zs:
        z = min(zs)
        tri = (0, 1, z)
        zs -= {
            (c - a) * pow((b - a) % n, -1, n) % n
            for a in tri
            for b in tri
            for c in tri
            if len({a, b, c}) == 3
        }
        reps.append(z)
        mats = np.zeros((len(ks), len(ds), len(ds)))
        for d in ds:
            vertices = [a * d % n for a in tri]
            mids, ids = [], []
            for a, b in zip(vertices, vertices[1:] + vertices[:1]):
                delta = (a - b) % n
                ids.append(idx[min(delta, n - delta)])
                mids.append((a + b) * pow(2, -1, n) % n)
            for i in range(3):
                for j in range(3):
                    mats[:, ids[i], ids[j]] += np.cos(
                        2 * np.pi * ((np.array(ks) * (mids[i] - mids[j])) % n) / n
                    )
        blocks.append(mats)
    return reps, ks, np.array(blocks)


def optimize(n, s):
    reps, ks, blocks = orbit_blocks(n, s)
    m = len(reps)
    w = np.full(m, 1 / m)
    cuts = []
    for step in range(100):
        mats = np.einsum("i,ikab->kab", w, blocks)
        vals, vecs = np.linalg.eigh(mats)
        worst = min(vals[:, 0])
        if worst > 1.000001:
            break
        for k in range(len(ks)):
            for j in np.where(vals[k] < max(worst + 0.01, 1.00001))[0]:
                v = vecs[k, :, j]
                cuts.append(np.r_[-np.einsum("a,iab,b->i", v, blocks[:, k], v), 1])
        lp = linprog(
            [0] * m + [-1],
            A_ub=cuts,
            b_ub=np.zeros(len(cuts)),
            A_eq=[[1] * m + [0]],
            b_eq=[1],
            bounds=[(0, 1)] * m + [(None, None)],
        )
        if lp.x[-1] <= 1.0000001 or lp.x[-1] - worst < 1e-7:
            break
        w = lp.x[:-1]
    print(n, s, "orbits", reps, "weights", w, "min", worst, "step", step, flush=True)
    return reps, w, worst


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("n", type=int)
    parser.add_argument("s", type=int)
    args = parser.parse_args()
    optimize(args.n, args.s)
