"""Check an exact obstruction for the specified seven-vertex SDP using raw labeled graphs."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations
import json
from math import sqrt
from pathlib import Path

from k4m_verify import BIT, perm_tables

COLEX = sorted(BIT, key=lambda t: t[::-1])


def positive_semidefinite(matrix):
    """Prove PSD by exact diagonal dominance or fraction-free Schur complements."""
    n = len(matrix)
    if not n:
        return True
    assert all(len(row) == n for row in matrix)
    assert all(matrix[i][j] == matrix[j][i] for i in range(n) for j in range(i))
    if min(matrix[i][i] for i in range(n)) < 0:
        return False
    # Floating point only proposes an integer factor. The residual test is exact.
    for eps in (1e-7, 1e-11):
        delta = max(matrix[i][i] for i in range(n)) * eps
        lower = []
        for i, line in enumerate(matrix):
            row = []
            for j in range(i):
                other = lower[j]
                row.append(
                    (line[j] - sum(a * b for a, b in zip(row, other))) / other[j]
                )
            diag = line[i] - delta - sum(a * a for a in row)
            if diag <= 0:
                break
            lower.append(row + [sqrt(diag)])
        if len(lower) != n:
            continue
        scale = 10**12
        factor = [[round(x * scale) for x in row] for row in lower]
        margins = [
            matrix[i][i] * scale**2 - sum(a * a for a in row)
            for i, row in enumerate(factor)
        ]
        for i in range(n):
            for j in range(i):
                residual = abs(
                    matrix[i][j] * scale**2
                    - sum(a * b for a, b in zip(factor[i], factor[j]))
                )
                margins[i] -= residual
                margins[j] -= residual
        if min(margins) >= 0:
            return True
    # The trailing matrix is a positive multiple of the current Schur complement.
    a = [row.copy() for row in matrix]
    previous = 1
    for k in range(n):
        pivot = a[k][k]
        if pivot < 0 or (pivot == 0 and any(a[k][k + 1 :])):
            return False
        if not pivot:
            continue
        for i in range(k + 1, n):
            for j in range(i, n):
                a[i][j], remainder = divmod(
                    pivot * a[i][j] - a[k][i] * a[k][j], previous
                )
                assert remainder == 0
        previous = pivot
    return True


def projection(vertices):
    bits = [
        BIT[tuple(sorted(vertices[i] for i in t))]
        for t in COLEX
        if max(t) < len(vertices)
    ]

    @cache
    def encode(value):
        return sum(1 << j for j, b in enumerate(bits) if value & b)

    mask = sum(bits)
    return lambda m: encode(m & mask)


@cache
def canonical_suffix(mask, n, roots):
    triples = [t for t in COLEX if max(t) < n]
    indices = {t: j for j, t in enumerate(triples)}
    es = [t for i, t in enumerate(triples) if mask >> i & 1]

    def image(order):
        return sum(1 << indices[tuple(sorted(order[i] for i in t))] for t in es)

    return min(image(tuple(range(roots)) + p) for p in permutations(range(roots, n)))


def ordinary_pair(root):
    k = (7 + root) // 2
    left = projection(tuple(range(k)))
    right = projection(tuple(range(root)) + tuple(range(k, 7)))
    prefix = projection(tuple(range(root)))

    def pair(m):
        typ = prefix(m)
        if typ != canonical_suffix(typ, root, 0):
            return None
        return (
            (root, typ),
            canonical_suffix(left(m), k, root),
            canonical_suffix(right(m), k, root),
        )

    return pair


def verify(data):
    p, q = data["trial"]
    upper, upper_q = data["degree_ceiling"]
    assert (p, q) == (573, 2000) and (upper, upper_q) == (28688849, 10**8)
    hosts = data["hosts"]
    total = data["mass"]
    assert total > 0 and sum(w for _, w in hosts) == total
    density = Fraction(sum(m.bit_count() * w for m, w in hosts), 35 * total)
    assert density == Fraction(*data["density"]) and density > Fraction(p, q)
    four_sets = [
        sum(BIT[t] for t in combinations(s, 3)) for s in combinations(range(7), 4)
    ]
    tables = perm_tables()
    gram = defaultdict(Counter)
    deg, freq, station = Counter(), Counter(), Counter()
    curves = [Counter() for _ in range(3)]
    subsets = [Counter() for _ in range(3)]
    flags = [ordinary_pair(r) for r in (1, 3, 5)]
    r4, r5, r6 = [projection(tuple(range(r))) for r in (4, 5, 6)]
    left, right = projection((0, 1, 2, 3, 4)), projection((0, 1, 2, 3, 5))
    ab, ac, ad, bc, bd, cd = [BIT[i, j, 6] for i, j in combinations(range(4), 2)]
    e0, e1, last = BIT[0, 5, 6], BIT[1, 5, 6], BIT[4, 5, 6]
    square_i, square_j = BIT[0, 1, 2], BIT[0, 1, 3]
    inside = [
        [sum(BIT[0, j, x] for j in range(1, i + 1)) for x in (4, 5, 6)]
        for i in (1, 2, 3)
    ]
    deletions = [projection(tuple(i for i in range(7) if i != v)) for v in range(7)]
    six_types = set()
    for host, _ in hosts:
        h = sum(BIT[t] for i, t in enumerate(COLEX) if host >> i & 1)
        six_types.update(canonical_suffix(project(h), 6, 0) for project in deletions)
    for host, w in hosts:
        assert type(w) is int and w > 0 and 0 <= host < 2**35
        h = sum(BIT[t] for i, t in enumerate(COLEX) if host >> i & 1)
        assert all((h & f).bit_count() < 3 for f in four_sets)
        chunks = [tab[(h >> (8 * i)) & 255] for i, tab in enumerate(tables)]
        labeled = Counter(map(sum, zip(*chunks, strict=True)))
        assert sum(labeled.values()) == 5040
        for m, count in labeled.items():
            weight = w * count
            for flag in flags:
                pair = flag(m)
                if pair is not None:
                    tag, i, j = pair
                    gram[tag][i, j] += weight
            five = r5(m)
            a, b = bool(m & e0), bool(m & e1)
            freq[five] += weight
            deg[five] += weight * a
            station[five] += weight * (a - b)
            six = r6(m)
            # e_i-e_5 spans every balanced direction on six labeled roots.
            if six in six_types:
                moment = gram["six-root Hessian", six]
                anchor = [bool(m & BIT[i, 5, 6]) for i in range(5)]
                for i in range(5):
                    moment[i, i] += weight * 2 * anchor[i]
                    for j in range(i):
                        value = weight * (
                            anchor[i] + anchor[j] - bool(m & BIT[j, i, 6])
                        )
                        moment[i, j] += value
                        moment[j, i] += value
            abv, acv, adv, bcv, bdv, cdv = (
                bool(m & x) for x in (ab, ac, ad, bc, bd, cd)
            )
            for acc, v in zip(
                curves,
                (
                    2 * acv + 2 * bcv - abv,
                    3 * acv + 6 * bcv - 2 * abv,
                    acv + adv + bcv + bdv - abv - cdv,
                ),
                strict=True,
            ):
                acc[six] += weight * v
            four = r4(m)
            subset_low = weight * (2 - 7 * bool(m & last))
            subset_high = weight * (upper - upper_q * bool(m & last))
            for i, tests in enumerate(inside):
                if all(m & test for test in tests):
                    subsets[i][four] += subset_low
                    if i == 0:
                        pair = int(bool(m & square_i)), int(bool(m & square_j))
                        gram["subset", "low"][pair] += subset_low
                        gram["subset", "high"][pair] += subset_high
            if four in (0, 1, 3):
                i, j = left(m), right(m)
                for v in range(4):
                    curvature = (
                        bool(m & BIT[v, 4, 6]) + bool(m & BIT[v, 5, 6]) - bool(m & last)
                    )
                    gram["anchor", four, v][i, j] += weight * curvature
    assert not any(station.values())
    assert all(
        q * deg[k] >= p * n and upper * n >= upper_q * deg[k] for k, n in freq.items()
    )
    assert all(min(tab.values(), default=0) >= 0 for tab in curves + subsets)
    print(
        f"{len(hosts)} hosts, {5040 * len(hosts)} labelings, density {density} = {float(density):.15f}"
    )
    print(
        "All degree equalities, floors, ceilings, curvature and subset inequalities pass."
    )
    constant_degree = all(
        deg[k] * density.denominator == count * density.numerator
        for k, count in freq.items()
    )
    if data.get("constant_degree"):
        assert constant_degree, (
            "A five-root conditional degree differs from the declared constant"
        )
    if constant_degree:
        print(f"Every supported five-root conditional degree equals {density}.")
    endpoint = min(density, *(Fraction(deg[k], count) for k, count in freq.items()))
    print(
        f"Feasible at every trial from 2/7 through {endpoint} = {float(endpoint):.15f}."
    )
    for tag, entries in gram.items():
        ids = sorted({v for pair, value in entries.items() if value for v in pair})
        matrix = [[entries[i, j] for j in ids] for i in ids]
        assert positive_semidefinite(matrix), (
            f"Indefinite block {tag}, dimension {len(ids)}"
        )
        print("PSD", tag, len(ids), flush=True)
    print(
        "Unrepresented root types and flags have zero rows. Exact obstruction verified."
    )


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("distribution", type=Path)
    args = parser.parse_args()
    verify(json.loads(args.distribution.read_text()))
