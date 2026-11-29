"""Certify the rigidity bound for every Fourier block with integer arithmetic."""

from fractions import Fraction
from math import isqrt
from pathlib import Path
import numpy as np
from fiber import SCALE, coefficients, kernel_signs, orbits


def phase_table(period, precision):
    # Machin's identity and alternating Taylor bounds give |pi - p| < 10^-13.
    def atan(q):
        return sum(
            Fraction((-1) ** j, (2 * j + 1) * q ** (2 * j + 1)) for j in range(12)
        )

    p = 16 * atan(5) - 4 * atan(239)
    assert Fraction(16, 25 * 5**25) + Fraction(4, 25 * 239**25) < Fraction(1, 10**13)
    re, im = [], []
    for j in range(period):
        # Evaluate at a rational argument of at most pi in absolute value.
        j = j if 2 * j <= period else j - period
        x = Fraction(round(2 * j * p / period * 10**12), 10**12)
        assert abs(x) < 4
        u, v = Fraction(1), x
        a, b = u, v
        for i in range(1, 16):
            u *= -x * x / ((2 * i) * (2 * i - 1))
            v *= -x * x / ((2 * i + 1) * (2 * i))
            a += u
            b += v
        # 4^32/32! < 10^-15. Including argument and rounding errors,
        # each component differs from its exact value by less than 1/PHASE.
        re.append(round(a * precision))
        im.append(round(b * precision))
    return np.array(re, dtype="int64"), np.array(im, dtype="int64")


def main(order, separation=None):
    period, PHASE, FACTOR, shift, lower, dataname = {
        781: (195, 10**6, 65536, 750000, 500000, "weights781.txt"),
        656: (65, 2000000, 2097152, 55000, 22000, "weights656.txt"),
        664: (13, 2000000, 2097152, 105000, 22000, "weights664.txt"),
        690: (13, 10**7, 524288, 1450000, 150000, "weights690.txt"),
        716: (65, 10**7, 524288, 400000, 100000, "weights716.txt"),
    }[order]
    if separation is None:
        separation = 5 if order == 656 else 1
    symmetric = (order, separation) == (656, 6)
    if separation != (5 if order == 656 else 1) and not symmetric:
        raise ValueError("No stored weights for this separation")
    if symmetric:
        dataname = "weights656-symmetric.txt"
    es, edge_ids, offsets, class_ids = orbits(order, separation, audit=True)
    m = len(es)
    assert (m, len(edge_ids)) == (
        {
            781: (310, 2156),
            716: (781, 4976),
            690: (3622, 22185),
            664: (3346, 19617),
            656: (655, 3813 if symmetric else 3814),
        }[order]
    )
    W = np.loadtxt(
        Path(__file__).resolve().parents[1] / "certificates" / dataname, dtype="int64"
    )
    assert W.shape == (len(edge_ids),) and 0 < W.min() and W.max() < 4 * SCALE
    if symmetric:
        vertices, reps, _, move = orbits(order, separation, details=True)
        assert {-v % 785 for v in vertices} == vertices
        lookup = {}
        for j, tri in enumerate(reps):
            for _ in range(period):
                lookup[tri] = j
                tri = tuple(sorted(move[v] for v in tri))
        assert all(
            W[j] == W[lookup[tuple(sorted(-v % 785 for v in tri))]]
            for j, tri in enumerate(reps)
        )
        from apex_paths import find

        assert find(order, separation)[0] == 0
    totals = np.zeros((m, 3), dtype="int64")
    np.add.at(totals, (edge_ids.ravel(), class_ids.ravel()), np.repeat(W, 3))
    assert totals.max() < 10 * SCALE and np.ptp(totals, axis=1).max() <= 12
    M = coefficients(es, edge_ids, offsets, W, period)
    assert np.abs(M).sum(axis=(0, 2)).max() < 250 * SCALE
    assert int(np.abs(M).sum(axis=0).max()) * PHASE < 2**63
    V = kernel_signs(es)
    if order in (664, 690):
        V = V[:, :1, :]
    pattern = V.shape[1]
    # Compute H times all twelve template signs directly on every row type.
    # This also checks the phase convention against the triangle incidence data.
    max_template_error = 0
    for r in range(pattern):
        result = np.zeros((m, 12), dtype="int64")
        for i in range(3):
            phases = (r + offsets - offsets[:, i, None]) % pattern
            signs = V[:, phases, edge_ids]
            terms = 3 * signs.sum(axis=2) - signs[:, :, i]
            np.add.at(result, edge_ids[:, i], (terms * W).T)
        max_template_error = max(max_template_error, int(np.abs(result).max()))
    assert max_template_error <= 144
    S = V.reshape(12, -1)
    types, multiplicity = np.unique(S, axis=1, return_counts=True)
    assert types.shape == (12, 10) and 12 * multiplicity.min() >= pattern * m
    G = types @ types.T
    assert np.array_equal(G @ G, 24 * G)
    lift = np.array([V[:, 0, :].T @ V[:, j, :] for j in range(pattern)])
    cr, si = phase_table(period, PHASE)
    idx = np.arange(period)

    # A contrary sign pair adds at least two to squared distance from the
    # template span; combine the exact rational constants from RESULTS.md.
    assert Fraction(9 * 144 * period * m, SCALE) < Fraction(2 * lower, PHASE)
    assert 2 * m * (10 * FACTOR) ** 2 < 2**63 and FACTOR**2 * PHASE < 2**63
    print("Verified maximum integer template residual", max_template_error, flush=True)
    max_error = 0
    for k in range(period // 2 + 1):
        arrays = []
        for table in (cr, si):
            phases = table[(idx * k) % period]
            # The checked columnwise absolute sums prevent overflow in each dot product.
            Z = np.einsum("i,ijk->jk", phases, M) // SCALE
            if k % (period // pattern) == 0:
                Z += np.einsum("i,ijk->jk", phases[:pattern], lift) // (pattern * m)
            arrays.append(Z)
        X, Y = arrays
        # Choose a Gaussian-integer lower triangular factor using only integer
        # dot products, integer division and the floor square root.
        A = np.zeros((m, m), dtype="int64")
        B = np.zeros_like(A)
        assert max(np.abs(X).max(), np.abs(Y).max()) < 100 * PHASE

        def factor_scale(v):
            q, r = np.divmod(v, PHASE)
            return q * FACTOR**2 + r * FACTOR**2 // PHASE

        biggest = 0
        for j in range(m):
            ar, bi = A[j, :j], B[j, :j]
            diagonal = (int(X[j, j]) - shift) * FACTOR**2 // PHASE
            pivot = isqrt(diagonal - int(ar @ ar + bi @ bi))
            assert 0 < pivot < 10 * FACTOR
            biggest = max(biggest, pivot)
            A[j, j] = pivot
            ax, bx = A[j + 1 :, :j], B[j + 1 :, :j]
            A[j + 1 :, j] = (factor_scale(X[j + 1 :, j]) - ax @ ar - bx @ bi) // pivot
            B[j + 1 :, j] = (factor_scale(Y[j + 1 :, j]) - bx @ ar + ax @ bi) // pivot
            assert max(np.abs(A[:, j]).max(), np.abs(B[:, j]).max()) < 10 * FACTOR
        # The lower off-diagonal real and imaginary residuals are each
        # less than pivot+1 in factor-squared units, by Euclidean division.
        # The diagonal square root leaves at most 2*pivot+1 units.
        # Use Hermitian symmetry to bound both halves from the lower half.
        if order == 656:
            # An independent check of the residual, including both halves of
            # every complex block, at the strongest order.
            def scaled_product(dot):
                q, r = np.divmod(dot, FACTOR**2)
                return q * PHASE + r * PHASE // FACTOR**2

            real_err = X - scaled_product(A @ A.T + B @ B.T)
            real_err[np.diag_indices(m)] -= shift
            imag_err = Y - scaled_product(B @ A.T - A @ B.T)
            row_error = int((np.abs(real_err) + np.abs(imag_err)).sum(axis=1).max())
            assert row_error + 2 * (250 + 12) + 6 * m < shift - lower

        residual = Fraction((2 * m + 2) * (biggest + 1), FACTOR**2)
        error = residual + Fraction(2 * (250 + 12) + 4 * m, PHASE)
        assert error < Fraction(shift - lower, PHASE), (k, error)
        max_error = max(max_error, error)
    print(
        "Verified order",
        order,
        "lower bound",
        Fraction(lower, PHASE),
        "upper bound on residual row sums",
        max_error,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    import argparse

    parser = argparse.ArgumentParser()
    parser.add_argument("order", type=int, choices=[656, 664, 690, 716, 781])
    parser.add_argument("--separation", type=int)
    args = parser.parse_args()
    main(args.order, args.separation)
