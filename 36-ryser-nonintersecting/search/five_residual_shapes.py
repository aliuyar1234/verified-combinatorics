"""Classify four projected rows that extend to an intersecting rank-five family of cover number four."""

from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product

# The first four witnesses were found by SAT or forcing. The final witness is
# the truncated plane of order four. All properties are checked below.
WITNESSES = [
    "00000 00013 00030 00300 01020 01102 01211 10012 10121 10200 11000 22001 23110 33001",
    "00000 10331 11000 22011 23230 23303 32033 32201 32330 33011 33021 33032 33101 33310",
    "00000 11000 22001 33010 01111 03102 30201 20120 32120 30012 02210 00023 00300 00030",
    "00000 11001 22012 33023 01113 10122 03202 20103 10213 12303 13110 13033",
]


def plane():
    def multiply(x, i):
        z = (x if i & 1 else 0) ^ (2 * x if i & 2 else 0)
        return z ^ (7 if z & 4 else 0)

    return [
        (x, *(multiply(x, i) ^ y for i in range(4)))
        for x, y in product(range(4), repeat=2)
    ]


def normalize(column):
    labels = {}
    return tuple(labels.setdefault(x, len(labels)) for x in column)


@lru_cache(None)
def canonical(columns):
    return min(
        tuple(sorted(normalize(col[i] for i in order) for col in columns))
        for order in permutations(range(4))
    )


def meet(a, b):
    return any(u == v for u, v in zip(a, b))


def has_cover(rows, budget):
    if not rows:
        return True
    return budget > 0 and any(
        has_cover([row for row in rows if row[p] != v], budget - 1)
        for p, v in enumerate(rows[0])
    )


def realized_shapes(family):
    assert all(len(row) == 5 for row in family)
    assert all(meet(a, b) for a, b in combinations(family, 2))
    assert not has_cover(family, 3) and has_cover(family, 4)
    for rows in combinations(family, 4):
        cols = list(zip(*rows))
        for p, q in combinations(range(5), 2):
            if len(set(cols[p])) == len(set(cols[q])) == 4:
                yield canonical(
                    tuple(
                        sorted(normalize(cols[j]) for j in range(5) if j not in (p, q))
                    )
                )


def classify():
    realized = set()
    for packed in WITNESSES:
        realized.update(
            realized_shapes([tuple(map(int, word)) for word in packed.split()])
        )
    realized.update(realized_shapes(plane()))

    parts = sorted({normalize(c) for c in product(range(4), repeat=4)})
    all_shapes = {
        canonical(cols)
        for cols in combinations_with_replacement(parts, 3)
        if all(
            any(col[i] == col[j] for col in cols) for i, j in combinations(range(4), 2)
        )
    }

    excluded = set()
    for cols in sorted(all_shapes):
        if cols in realized:
            continue
        seed = [(i, i, *(col[i] for col in cols)) for i in range(4)]
        # Include one extra label in each part. Queries may use only old labels,
        # so a cover of these traces covers every possible additional row.
        alphabet = [range(max(col) + 2) for col in zip(*seed)]
        live = [a for a in product(*alphabet) if all(meet(a, row) for row in seed)]
        vertices = sorted({(p, v) for row in seed for p, v in enumerate(row)})
        query = next(
            (
                q
                for q in combinations(vertices, 3)
                if all(any(a[p] == v for p, v in q) for a in live)
            ),
            None,
        )
        assert query is not None, cols
        excluded.add(cols)
        print("excluded", *("".join(map(str, col)) for col in cols), "cover", query)
    assert realized | excluded == all_shapes and len(all_shapes) == 25
    print(f"total={len(all_shapes)} excluded={len(excluded)} realized={len(realized)}")


if __name__ == "__main__":
    classify()
