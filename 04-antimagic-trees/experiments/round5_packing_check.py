"""Check the unit-scaling obstructions and the order-27 branch-root profile."""
from itertools import combinations, permutations, product
from math import gcd
import json

from round4_packing_gap import example
from round4_two_swaps_table import TABLE, options, shapes, solve


def triples(q, indices):
    return {(a, b, c) for a, b, c in combinations(sorted(indices), 3)
            if a + b == c or a + b + c == q}


def check_units(q, e):
    indices = set(range(1, q // 2 + 1))
    original = indices - set(range(1, e + 1))
    count = 0
    for u in range(1, q):
        if gcd(q, u) != 1:
            continue
        def image(x):
            return min((u * x) % q, (-u * x) % q)
        complement = indices - {image(x) for x in indices - original}
        assert complement == {image(x) for x in original}
        assert triples(q, complement) == {
            tuple(sorted(image(x) for x in tri)) for tri in triples(q, original)}
        assert not triples(q, complement)
        count += 1
    print(f'q={q}, e={e}: zero triples for all {count} units')


def check_profiles():
    q = 27
    rows = json.loads(TABLE.read_text())
    accepted = set()
    for row in rows:
        if row["modulus"] not in (0, q):
            continue
        for names in permutations(range(4)):
            accepted.add(tuple(sorted((names[o] if o >= 0 else o,
                                       tuple(sorted(names[i] for i in p)), w)
                                      for o, p, w in row["shape"])))
    g, sites = example()
    for shape, ctx in shapes(g, sites):
        checked = 0
        for widths in product(*(options(*b) for b in shape)):
            if sum(widths) % 2 or sum(widths) > 18:
                continue
            core = tuple(sorted((o, p, w) for (o, p, _), w in zip(shape, widths) if w))
            assert core not in accepted
            checked += 1
        print(f'order-27 root {ctx[0]}: {checked} eligible width allocations, zero catalog matches')


def check_alternative_rows():
    # At order 17 a five-pair core leaves exactly one triple and no spare.
    q, e = 17, 5
    rows = json.loads(TABLE.read_text())
    indices = set(range(1, q // 2 + 1))
    palettes = [tuple(sorted(indices - set(t))) for t in triples(q, indices)]
    incompatible = []
    for number, row in enumerate(rows):
        if row["modulus"] or sum(w for _, _, w in row["shape"]) != 2 * e:
            continue
        shape = tuple((owner, tuple(pins), width) for owner, pins, width in row["shape"])
        if all(solve(shape, q, palette) is None for palette in palettes):
            incompatible.append(number)
    assert incompatible == [58, 60, 95, 96]
    print(f'q=17, e=5: rows {incompatible} admit no same-shape witness on any of '
          f'the {len(palettes)} palettes leaving one triple (zero-based row numbers)')


if __name__ == '__main__':
    check_units(27, 9)
    check_units(15, 4)
    check_profiles()
    check_alternative_rows()
