"""Independent stdlib-only exact verification of a seven-vertex sum-of-squares dual.

Generate all host classes, then count by ordered roots and partitions of their
complement. The solver's coefficient generator enumerates full permutations.
"""

from array import array
from fractions import Fraction
from itertools import combinations, permutations
from math import factorial
import gzip
import json
import sys


def bit(i, j):
    u, v = sorted((i, j))
    return 1 << (v * (v - 1) // 2 + u)


def positions(order):
    return tuple(bit(i, j) for k, j in enumerate(order) for i in order[:k])


def project(h, pos):
    return sum(1 << k for k, b in enumerate(pos) if h & b)


def all_hosts():
    edges = [(i, j) for j in range(7) for i in range(j)]
    # A precomputed image for each seven-bit chunk and vertex permutation.
    chunks = [[array("i") for _ in range(128)] for _ in range(3)]
    for p in permutations(range(7)):
        action = [bit(p[i], p[j]) for i, j in edges]
        for part, table in enumerate(chunks):
            images = [0]
            for b in action[7 * part : 7 * (part + 1)]:
                images.extend([v | b for v in images])
            for dst, v in zip(table, images):
                dst.append(v)
    seen = bytearray(1 << 21)
    full = len(seen) - 1
    reps = []
    for h in range(full + 1):
        if seen[h]:
            continue
        reps.append(h)
        parts = [table[(h >> (7 * i)) & 127] for i, table in enumerate(chunks)]
        for a, b, c in zip(*parts):
            g = a | b | c
            seen[g] = seen[full ^ g] = 1
    if len(reps) != 522:
        raise ValueError("incorrect class count")
    return reps


def flag_indices(t, k):
    rm = (1 << (t * (t - 1) // 2)) - 1
    fm = (1 << (k * (k - 1) // 2)) - 1
    perms = [positions(p) for p in permutations(range(t))]
    canon = [min(project(s, p) for p in perms) for s in range(rm + 1)]
    types = [s for s in range(rm + 1) if s == canon[s] and s <= canon[s ^ rm]]
    perms = [positions(tuple(range(t)) + s) for s in permutations(range(t, k))]
    ids = [-1] * (fm + 1)
    sizes = {}
    for s in types:
        d = 0
        for g in range(s, fm + 1, rm + 1):
            if ids[g] != -1:
                continue
            for p in perms:
                ids[project(g, p)] = d
            d += 1
        sizes[s] = d
    return sizes, ids


def path_count(g):
    total = 0
    for s in combinations(range(7), 4):
        deg = sorted(sum(bool(g & bit(i, j)) for j in s if i != j) for i in s)
        total += deg == [1, 1, 2, 2]
    return total


def rooted_partitions(t, r):
    for roots in permutations(range(7), t):
        others = tuple(i for i in range(7) if i not in roots)
        root = positions(roots)
        arms = []
        # Each unordered partition contributes both orientations in a symmetric Gram.
        for left in combinations(others, r):
            if others[0] not in left:
                continue
            right = tuple(i for i in others if i not in left)
            arms.append(
                (
                    positions(roots + left)[len(root) :],
                    positions(roots + right)[len(root) :],
                )
            )
        yield root, arms


def main():
    with gzip.open(sys.argv[1], "rt") as f:
        cert = json.load(f)
    scale = cert["scale"]
    factors = iter(cert["factors"])
    if type(scale) is not int or scale <= 0:
        raise ValueError("invalid scale")
    hosts = all_hosts()
    scores = [path_count(h) * scale**2 for h in hosts]
    for t in (1, 3, 5):
        r = (7 - t) // 2
        k = t + r
        ebits = t * (t - 1) // 2
        rm = (1 << ebits) - 1
        fm = (1 << (k * (k - 1) // 2)) - 1
        dims, ids = flag_indices(t, k)
        grams = {}
        for s, d in dims.items():
            factor = next(factors)
            if any(len(v) != d or any(type(x) is not int for x in v) for v in factor):
                raise ValueError("bad factor")
            grams[s] = [
                [sum(v[i] * v[j] for v in factor) for j in range(d)] for i in range(d)
            ]
        partitions = list(rooted_partitions(t, r))
        for hi, h in enumerate(hosts):
            terms = 0
            for root, arms in partitions:
                s = project(h, root)
                g = grams.get(s)
                gc = grams.get(s ^ rm)
                if g is None and gc is None:
                    continue
                for left, right in arms:
                    a = s | (project(h, left) << ebits)
                    b = s | (project(h, right) << ebits)
                    if g is not None:
                        terms += g[ids[a]][ids[b]]
                    if gc is not None:
                        terms += gc[ids[fm ^ a]][ids[fm ^ b]]
            scores[hi] += 35 * 2 * factorial(r) ** 2 * terms
    if next(factors, None) is not None:
        raise ValueError("trailing factors")
    upper = Fraction(max(scores), 35 * scale**2)
    print(
        "hosts",
        len(hosts),
        "worst host",
        hosts[scores.index(max(scores))],
        "bound",
        upper,
        "approx",
        float(upper),
    )


if __name__ == "__main__":
    main()
