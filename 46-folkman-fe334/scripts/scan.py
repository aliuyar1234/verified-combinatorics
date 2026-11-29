"""Enumerate symmetric cyclic unit subgroups and test dense K4-free graphs."""

from math import gcd
from weighted import optimize, subgroup

for n in range(101, 785, 2):
    if gcd(15, n) > 1:
        continue  # Reduction modulo 3 or 5 gives a triangle-avoiding coloring.
    seen = set()
    for s in range(2, n):
        if gcd(n, s) != 1:
            continue
        group = frozenset(subgroup(n, s))
        if group in seen or n - 1 not in group:
            continue
        seen.add(group)
        zs = [z for z in group if z - 1 in group]
        if len(zs) < 6 or any((a - b) % n in group for a in zs for b in zs):
            continue
        optimize(n, s)
