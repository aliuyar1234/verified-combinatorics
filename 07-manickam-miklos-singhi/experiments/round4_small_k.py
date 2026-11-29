"""Exact chamber sweep for sorted weights taking at most three distinct values."""

from collections import defaultdict
from fractions import Fraction
from math import comb


def minimum(n, k):
    # Subtract the mean: every weight vector of nonnegative total can only
    # lose qualifying subsets. Up to positive rescaling, each nonconstant
    # sorted zero-sum vector with cuts at p and q is a convex combination
    # of the two centered prefix indicators.
    best = comb(n, k)
    chambers = 0
    for p in range(1, n - 1):
        for q in range(p + 1, n):
            jumps = defaultdict(int)
            count = 0
            mass = 0
            for i in range(min(p, k) + 1):
                for j in range(min(q - p, k - i) + 1):
                    t = k - i - j
                    if t > n - q:
                        continue
                    weight = comb(p, i) * comb(q - p, j) * comb(n - q, t)
                    mass += weight
                    left = n * i - k * p
                    right = n * (i + j) - k * q
                    if left > 0 or (left == 0 and right >= 0):
                        count += weight
                    if left * right < 0:
                        jumps[Fraction(left, left - right)] += weight if right > 0 else -weight
            assert mass == comb(n, k)
            # At a breakpoint, all crossing sets count as nonnegative, so
            # the value there is at least the smaller adjacent chamber value.
            # The same argument covers the two-level endpoints.
            best = min(best, count)
            chambers += len(jumps) + 1
            for point in sorted(jumps):
                count += jumps[point]
                best = min(best, count)
    return best, chambers


if __name__ == "__main__":
    for k in range(3, 9):
        for n in range(4 * k + 1, 5 * k):
            value, chambers = minimum(n, k)
            target = comb(n - 1, k - 1)
            print(f"k={k} n={n} chambers={chambers} minimum={value} target={target}")
            assert value == target
