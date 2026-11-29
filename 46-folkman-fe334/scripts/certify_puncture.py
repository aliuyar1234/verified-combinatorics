"""Integer residual check for period-13 punctures, with untrusted Cholesky hints."""

from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from pathlib import Path
import numpy as np
from scipy.linalg import cholesky
from fiber import SCALE, coefficients, kernel_signs, orbits
from apex_paths import find

# Proposals for an integer frame. Their properties are checked below.
COS = (
    536870912,
    475375584,
    304977439,
    64712637,
    -190377049,
    -401853648,
    -521270419,
    -521270419,
    -401853648,
    -190377049,
    64712637,
    304977439,
    475375584,
)
SIN = (
    0,
    249496353,
    441836099,
    532956519,
    501983023,
    356011266,
    128481619,
    -128481619,
    -356011266,
    -501983023,
    -532956519,
    -441836099,
    -249496353,
)


def check_frame(P):
    h = len(COS)
    assert (COS[0], SIN[0]) == (P, 0)
    assert all((COS[-i], SIN[-i]) == (COS[i], -SIN[i]) for i in range(h))
    frame_error = shift_error = 0
    for r in range(h):
        for s in range(h):
            terms = []
            for k in range(h):
                a, b = (k * r) % h, (k * s) % h
                terms.append(
                    (
                        COS[a] * COS[b] + SIN[a] * SIN[b],
                        COS[a] * SIN[b] - SIN[a] * COS[b],
                    )
                )
            frame_error = max(
                frame_error, abs(sum(x for x, _ in terms) - (r == s) * h * P**2)
            )
            for d in range(h):
                c = sum(
                    x * COS[k * d % h] + y * SIN[k * d % h]
                    for k, (x, y) in enumerate(terms)
                )
                shift_error = max(shift_error, abs(c - ((r + d) % h == s) * h * P**3))
    assert frame_error <= 26 * P and shift_error <= 52 * P**2
    return Fraction(frame_error, P**2), Fraction(shift_error, P**3)


def gram_error(X, Y, A, B, shift, ratio):
    """All acceptance arithmetic below uses integers. Only visit triangular blocks."""
    m = len(A)
    size = 96
    for factor in (A, B):
        assert -(2**30) < int(factor.min()) <= int(factor.max()) < 2**30
        assert not np.any(np.triu(factor, 1))
    # Bound dot products and every signed partial sum by Cauchy-Schwarz.
    # Square four entries at a time before switching to unbounded accumulators.
    norms = np.zeros(m, dtype=object)
    for start in range(0, m, 4):
        c = A[:, start : start + 4]
        d = B[:, start : start + 4]
        norms += (c * c + d * d).sum(axis=1)
    assert max(norms) < 2**61

    def tile(pair):
        i, j = pair
        stop = min(m, j + size)
        ix = slice(i, min(m, i + size))
        jx = slice(j, stop)
        a, b = A[ix, :stop], B[ix, :stop]
        c, d = A[jx, :stop], B[jx, :stop]

        def dot(u, v):
            return np.einsum("ik,jk->ij", u, v)

        re = (dot(a, c) + dot(b, d)) // ratio
        imag_product = dot(b, c) - dot(a, d)
        im = imag_product // ratio
        if i == j:
            re[np.diag_indices(len(re))] += shift
        errors = np.abs(X[ix, jx] - re) + np.abs(Y[ix, jx] - im)
        upper = None
        if i != j:
            upper = (
                np.abs(X[jx, ix].T - re)
                + np.abs(Y[jx, ix].T - (-imag_product // ratio))
            ).sum(axis=0)
        return ix, jx, errors.sum(axis=1), upper

    rows = np.zeros(m, dtype="int64")
    pairs = [(i, j) for i in range(0, m, size) for j in range(0, i + 1, size)]
    with ThreadPoolExecutor(6) as pool:
        for ix, jx, a, b in pool.map(tile, pairs):
            rows[ix] += a
            if b is not None:
                rows[jx] += b
    return int(rows.max())


def main(order, sep, filename, shift_units, centered=False, drop=0):
    assert 0 < shift_units <= 100000
    p = 13
    P = 2**29
    F = 2**27 if order == 652 else 2**26
    shift = P * shift_units // 100000
    es, edge_ids, offsets, _ = orbits(order, sep, audit=True)
    m = len(es)
    W = np.loadtxt(filename, dtype="int64")
    assert (
        W.shape == (len(edge_ids),)
        and -4 * SCALE < int(W.min()) <= int(W.max()) < 4 * SCALE
    )
    V = kernel_signs(es)[:, 0, :]
    M = coefficients(es, edge_ids, offsets, W, p)
    rows = int(np.abs(M).sum(axis=(0, 2)).max())
    assert rows < 400 * SCALE
    signs = V[:, edge_ids]
    error = np.zeros((m, 12), dtype="int64")
    for i in range(3):
        np.add.at(
            error, edge_ids[:, i], ((3 * signs.sum(axis=2) - signs[:, :, i]) * W).T
        )
    eta = int(np.abs(error).max())
    assert eta <= 144
    types, freq = np.unique(V, axis=1, return_counts=True)
    G = types @ types.T
    assert (
        types.shape == (12, 10)
        and freq.min() * 12 >= m
        and np.array_equal(G @ G, 24 * G)
    )
    lift = V.T @ V
    frame_error, shift_error = check_frame(P)
    cr, si = np.array(COS), np.array(SIN)
    if centered:
        # Q adds a positive scalar diagonal and subtracts the class Laplacian.
        # In frequency zero conjugate by D = I + V.T V. All other blocks
        # are untouched. The physical map is I + S S.T / p, hence invertible.
        gain, half_slack = (200000, 2) if order == 652 else (16000000, 216)
        ntype = p * freq
        c = (gain + int(ntype.min()) - 1) // int(ntype.min())
        cls = np.array([tuple(sorted((a % 5, b % 5))) for a, b in es])
        same = (cls[:, None, :] == cls[None, :, :]).all(axis=2).astype("int64")
        mult = p * same.sum(axis=1)
        assert mult.min() * c >= gain
        T = V.T
        U = error + half_slack * T
        # The class Laplacian kills every template exactly.
        assert np.array_equal((mult[:, None] * T), p * same @ T)
        correction = U @ V + T @ U.T + T @ (V @ U) @ V + p * c * same
        assert np.array_equal(correction, correction.T)
        allowance = half_slack - c * mult
        M[0, np.arange(m), np.arange(m)] += allowance
        rows = int(np.abs(M).sum(axis=(0, 2)).max())
    margin = shift
    # Split each coefficient before the phase dot product. Recombine the
    # quotient and remainder without ever forming an overflowing product.
    hi, lo = np.divmod(M, 2**16)
    assert int(np.abs(hi).sum(axis=0).max()) * P < 2**62

    def transform(ph):
        hi_dot = np.einsum("d,dij->ij", ph, hi)
        q, r = np.divmod(hi_dot, SCALE)
        lo_dot = np.einsum("d,dij->ij", ph, lo)
        return q * 2**16 + (r * 2**16 + lo_dot) // SCALE

    for k in range(7):
        phase = np.arange(p) * k % p
        X = transform(cr[phase])
        Y = transform(si[phase])
        if k == 0:
            if centered:
                assert int(np.abs(correction).max()) * P < 2**62
                X += P * correction // SCALE
            else:
                X += P * lift // m
        H = X.astype(complex) + 1j * Y
        H[np.diag_indices(m)] -= shift
        L = cholesky(H / P, lower=True, check_finite=True)
        A = np.rint(L.real * F).astype("int64")
        B = np.rint(L.imag * F).astype("int64")
        if drop:
            keep = np.abs(A) + np.abs(B) >= drop
            A[~keep] = 0
            B[~keep] = 0
            print(
                "frequency",
                k,
                "nonzero complex entries",
                np.count_nonzero((A != 0) | (B != 0)),
            )
        # Both output triangles are checked. Ten units per column cover the
        # target Fourier floors and rounding the exact Gram to the phase scale.
        residual = gram_error(X, Y, A, B, shift, F**2 // P) + 10 * m
        margin = min(margin, shift - residual)
        print("frequency", k, "lower bound", Fraction(shift - residual, P), flush=True)
    lower = (
        Fraction(margin, P) * (1 - frame_error) - Fraction(rows, SCALE) * shift_error
    )
    assert margin > 0 and lower > 0
    if not centered:
        assert Fraction(9 * eta * p * m, SCALE) < 2 * lower
    shift_apex, hood, _ = find(order, sep)
    print(
        "Verified",
        order,
        "base edges",
        p * m,
        "triangles",
        p * len(edge_ids),
        "apex shift",
        shift_apex,
        "apex degree",
        len(hood),
        "template residual",
        eta,
        "lower bound",
        lower,
    )


if __name__ == "__main__":
    import argparse

    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    a = argparse.ArgumentParser()
    a.add_argument("order", type=int, choices=[604, 617, 630, 643, 652, 653, 654, 655])
    a.add_argument("separation", type=int)
    a.add_argument("weights", type=Path)
    a.add_argument("--centered", action="store_true")
    a.add_argument(
        "--drop",
        type=int,
        default=0,
        help="drop complex Cholesky entries below this integer L1 threshold",
    )
    a.add_argument("shift", type=int, help="diagonal shift in units of 1/100000")
    args = a.parse_args()
    main(
        args.order, args.separation, args.weights, args.shift, args.centered, args.drop
    )
