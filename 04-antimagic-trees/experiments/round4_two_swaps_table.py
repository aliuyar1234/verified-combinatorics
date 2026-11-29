"""Build and replay signed two-swap cores for four degree-two sites.

A row consumes every signed index 1..e once with each sign. If its integer
equations hold it is valid modulo every odd q > 2e. A modular row carries
its specific q. Leftover slots use opposite pairs or twin zero-sum triples.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
import argparse
import json
from pathlib import Path

from tree_census import orient, tree_orders, edge, verify

TABLE = Path(__file__).with_name("round4_two_swaps_rows.json")


@lru_cache(None)
def supply(q, e, count):
    """Find count disjoint triples among the indices strictly above e."""
    if not count:
        return ()
    candidates = [
        t
        for t in combinations(range(e + 1, (q + 1) // 2), 3)
        if t[0] + t[1] == t[2] or sum(t) == q
    ]

    def choose(start, left, used):
        if not left:
            return ()
        for i in range(start, len(candidates)):
            t = candidates[i]
            if not used.intersection(t):
                rest = choose(i + 1, left - 1, used.union(t))
                if rest is not None:
                    return (t,) + rest
        return None

    return choose(0, count, set())


@lru_cache(None)
def solve(shape, modulus, indices=()):
    e = sum(w for _, _, w in shape) // 2
    indices = indices or tuple(range(1, e + 1))
    assert len(indices) == e
    labels = indices + tuple(-i for i in reversed(indices))
    mod = modulus or (4 * e * max(indices) + 1)
    # Negation allows the first incoming label to be positive.
    count = sum(owner >= 0 for owner, _, _ in shape)
    partners = (
        ((1, 0, 3, 2), (2, 3, 0, 1), (3, 2, 1, 0))
        if count == 4
        else ((1, 2, 0), (2, 0, 1))
    )
    for partner in partners:
        if any(owner >= 0 and partner[owner] in pins for owner, pins, _ in shape):
            continue
        for inc in permutations(labels, count):
            if inc[0] < 0:
                continue
            out = tuple((inc[j] - inc[i]) % mod for i, j in enumerate(partner))
            out = tuple(x - mod if x > mod // 2 else x for x in out)
            if any(x not in labels for x in out):
                continue
            blocks = []
            unused = set(labels)
            for owner, pins, width in shape:
                row = tuple(inc[j] for j in pins)
                if owner >= 0:
                    if row and row != (out[owner],):
                        break
                    row = (out[owner],)
                if not unused.issuperset(row):
                    break
                unused.difference_update(row)
                blocks.append(row)
            else:

                def fill(k, pool):
                    if k == len(blocks):
                        return () if not pool else None
                    row = blocks[k]
                    owner, _, width = shape[k]
                    for tail in combinations(sorted(pool), width - len(row)):
                        block = row + tail
                        if owner < 0 and sum(block) % mod:
                            continue
                        more = fill(k + 1, pool.difference(tail))
                        if more is not None:
                            return (block,) + more

                result = fill(0, unused)
                if result is not None:
                    return (inc, partner, result)
    return None


def options(owner, pins, width):
    if owner >= 0:
        return (1,)
    return tuple(
        i for i in range(width + 1) if i >= len(pins) and i != 1 and width - i != 1
    )


@lru_cache(None)
def plans(q, shape):
    choices = []
    for widths in product(*(options(*row) for row in shape)):
        size = sum(widths)
        if size % 2 or size > 18 or size < 6:
            continue
        leftover = [w - k for (_, _, w), k in zip(shape, widths)]
        odd = sum(k % 2 for k in leftover)
        e = size // 2
        triples = supply(q, e, odd // 2)
        if triples is None:
            continue
        core = tuple((u, p, k) for (u, p, _), k in zip(shape, widths) if k)
        choices.append((e, core, widths, triples))
    return sorted(choices)


def shapes(graph, sites):
    for r, ns in enumerate(graph):
        if len(ns) < 3:
            continue
        parent, ch = orient(graph, r)

        # Canonicalize the four names independently of input vertex numbering.
        def make(order):
            ids = {v: i for i, v in enumerate(order)}
            rows = sorted(
                (
                    (
                        ids.get(v, -1),
                        tuple(sorted(ids[w] for w in kids if w in ids)),
                        len(kids),
                    ),
                    v,
                )
                for v, kids in enumerate(ch)
                if kids
            )
            return tuple(row for row, _ in rows), tuple(v for _, v in rows), order

        shape, vs, order = min(map(make, permutations(sites)))
        yield shape, (r, parent, ch, vs, order)


def replay(q, shape, context, plan, witness):
    _, _, widths, triples = plan
    inc, partners, blocks = witness
    r, parent, ch, vs, sites = context
    values = dict(zip(sites, inc))
    used = {abs(x) for block in blocks for x in block}
    tri = []
    for a, b, c in triples:
        t = (a, b, -c if a + b == c else c)
        tri.extend((t, tuple(-x for x in t)))
        used.update((a, b, c))
    pairs = [(k, -k) for k in range(1, (q + 1) // 2) if k not in used]
    core = iter(blocks)
    for (_, pins, w), v, k in zip(shape, vs, widths):
        row = list(next(core)) if k else []
        for i in pins:
            row.remove(inc[i])
        if (w - k) % 2:
            row.extend(tri.pop())
        for _ in range((w - k - 3 * ((w - k) % 2)) // 2):
            row.extend(pairs.pop())
        free = [w for w in ch[v] if w not in sites]
        values.update(zip(free, row, strict=True))
    assert not pairs and not tri
    labels = {edge(parent[v], v): x % q for v, x in values.items()}
    sums = verify(ch_to_graph(ch, parent, r), labels, q)
    assert sums[r] % q == 0
    assert all(sums[v] % q == inc[partners[i]] % q for i, v in enumerate(sites))
    return labels, sums


def ch_to_graph(ch, parent, r):
    return [kids if v == r else [parent[v], *kids] for v, kids in enumerate(ch)]


def run(through, generate):
    rows = (
        {}
        if generate
        else {
            (tuple((o, tuple(p), w) for o, p, w in row["shape"]), row["modulus"]): row[
                "witness"
            ]
            for row in json.loads(TABLE.read_text())
        }
    )

    def find(q, shape):
        for mod in (0, q):
            for plan in plans(q, shape):
                key = (plan[1], mod)
                wit = solve(*key) if generate else rows.get(key)
                if wit is not None:
                    return plan, key, wit

    find = lru_cache(None)(find)
    for q, trees in tree_orders(through):
        if q % 2 == 0:
            continue
        stats = Counter()
        for g in trees:
            sites = [v for v, ns in enumerate(g) if len(ns) == 2]
            if len(sites) != 4:
                continue
            if q == 9 and any(set(sites) <= set(ns) for ns in g):
                stats["common_neighbor"] += 1
                continue
            for shape, context in shapes(g, sites):
                result = find(q, shape)
                if result:
                    plan, key, wit = result
                    replay(q, shape, context, plan, wit)
                    rows[key] = wit
                    stats["modular" if key[1] else "integer"] += 1
                    break
            else:
                raise AssertionError(("uncovered", q, g))
        print(q, dict(stats), flush=True)
    if generate:
        TABLE.write_text(
            json.dumps(
                [
                    dict(shape=sh, modulus=m, witness=w)
                    for (sh, m), w in sorted(rows.items())
                ],
                separators=(",", ":"),
            )
            + "\n"
        )
    print(len(rows), "rows", flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--generate", action="store_true")
    p.add_argument("--through", type=int, default=17)
    args = p.parse_args()
    run(args.through, args.generate)
