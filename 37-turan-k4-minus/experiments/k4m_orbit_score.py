"""Contract each simultaneous root orbit once per pair of flag masks."""

from functools import cache
from itertools import combinations, permutations
from math import factorial


def make_scorer(blocks, matrices, weights, bit):
    vertex_set = set(range(7))

    @cache
    def mapping(order):
        return tuple(
            (bit[tuple(sorted(order[i] for i in e))], bit[e])
            for e in combinations(range(len(order)), 3)
        )

    def extract(host, shifts):
        return sum(dst for src, dst in shifts if host & src)

    groups = []
    for r in (1, 3, 5):
        k = (7 + r) // 2
        tail = k - r
        labels = {
            m: (t, i)
            for rr, t, _, lookup in blocks
            if rr == r
            for m, i in lookup.items()
        }
        relabel = [mapping(p + tuple(range(r, k))) for p in permutations(range(r))]

        # Cache on masks, so later hosts with the same two flags reuse the
        # simultaneous average. This keeps relative ordering of the roots.
        def block_average(labels, relabel):
            @cache
            def images(mask):
                return tuple(labels.get(extract(mask, trans)) for trans in relabel)

            @cache
            def average(a, b):
                total = 0
                for left, right in zip(images(a), images(b), strict=True):
                    if left is not None:
                        t, i = left
                        other, j = right
                        assert t == other
                        total += weights[t] * matrices[t][i][j]
                    else:
                        assert right is None
                return total

            return average

        splits = []
        for roots in combinations(range(7), r):
            rest = sorted(vertex_set.difference(roots))
            for choice in combinations(rest[1:], tail - 1):
                left = (rest[0],) + choice
                right = tuple(x for x in rest if x not in left)
                splits.append((mapping(roots + left), mapping(roots + right)))
        groups.append(
            (splits, 2 * factorial(tail) ** 2, block_average(labels, relabel))
        )
    assert [len(g[0]) for g in groups] == [70, 105, 21]

    def score(host):
        result = 0
        for splits, mult, average in groups:
            partial = 0
            for left, right in splits:
                a, b = extract(host, left), extract(host, right)
                partial += average(min(a, b), max(a, b))
            result += mult * partial
        return result

    return score


def degree_scorer(cert, bit):
    """420 root choices; each represents 3! orders of spectators and 2 tail orders."""
    rows = cert.get("root_rows", [])
    if any(r["kind"] != "degrees" for r in rows):
        raise ValueError("contracted degree check requires signed degree rows")
    triples = sorted(combinations(range(5), 3), key=lambda e: e[::-1])
    coeff = {}
    for row in rows:
        for suffix in permutations(range(2, 5)):
            p = (0, 1) + suffix
            m = sum(
                1 << triples.index(tuple(sorted(p[x] for x in e)))
                for i, e in enumerate(triples)
                if row["colex_mask"] & (1 << i)
            )
            assert coeff.setdefault(m, row["weight"]) == row["weight"]
    terms = []
    for a, b in permutations(range(7), 2):
        rem = sorted(set(range(7)) - {a, b})
        for spectators in combinations(rem, 3):
            root = (a, b) + spectators
            tail = tuple(x for x in rem if x not in spectators)
            terms.append(
                (
                    bit[tuple(sorted((a,) + tail))],
                    bit[tuple(sorted((b,) + tail))],
                    [
                        (bit[tuple(sorted(root[x] for x in e))], 1 << i)
                        for i, e in enumerate(triples)
                    ],
                )
            )
    assert len(terms) == 420

    def score(host):
        total = 0
        for a, b, shifts in terms:
            sign = bool(host & a) - bool(host & b)
            if sign:
                mask = sum(dst for src, dst in shifts if src & host)
                total += sign * coeff.get(mask, 0)
        return 12 * total

    return score
