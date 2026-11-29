"""Test the two singleton capacity inequalities after normalizing B = T = 1."""

from fractions import Fraction
from math import comb


def capacities(coefficient, k=1000):
    n = int(coefficient * k * k) + k - 1
    star = comb(n - 1, k - 1)
    d = Fraction(comb(n - 2 * k, k - 1), star)
    v = Fraction(comb(n - k, k - 1), star)
    f = v * Fraction(k - 1, n - k)

    # Set the normalized variables at the lower bounds supplied by the
    # signed masses. These variables describe a relaxation of the proof.
    c = (v - k * f) / (1 - (k - 1) * f)
    singletons = (v - k * f) / c
    a = (singletons + f / c) * (1 - c) / (d + v * (1 - c) / c)
    x = (c - a) / (k - 1)
    star_singletons = (v * a - f) / c
    small = d * (1 + c - a) + singletons * (1 - c)
    large = d * (1 + c - x) + star_singletons * (1 - c)
    return n, small, large


if __name__ == "__main__":
    for coefficient in (Fraction(3), Fraction(16, 5), Fraction(7, 2)):
        n, small, large = capacities(coefficient)
        print(f"c={coefficient} n={n} capacity ratios {float(small):.9f} {float(large):.9f}")
        if coefficient <= Fraction(16, 5):
            assert small < 1 and large < 1
