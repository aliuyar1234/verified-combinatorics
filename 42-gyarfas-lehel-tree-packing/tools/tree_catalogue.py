"""Labelled representatives and growth witnesses for parity certificates."""

import pynauty


def adjacent(g, i, j):
    return bool(g[i] & 1 << j)


def graph(n, pairs):
    rows = [0] * n
    for a, b in pairs:
        rows[a] |= 1 << b
        rows[b] |= 1 << a
    return tuple(rows)


def edges(g):
    return [
        (i, j) for i in range(len(g)) for j in range(i + 1, len(g)) if adjacent(g, i, j)
    ]


def mask(g):
    return sum(1 << (16 * i + j) for i, j in edges(g))


def code(p):
    forward = sum(x << (4 * i) for i, x in enumerate(p))
    inverse = sum(i << (4 * x) for i, x in enumerate(p))
    return forward | (inverse << 64)


def half(n):
    return graph(
        n, [(i, j) for i in range(n) for j in range(i + 1, n) if i + j >= n - 1]
    )


def canon(g):
    if not g:
        return (), []
    n = len(g)
    a = pynauty.Graph(
        n,
        adjacency_dict={
            i: [j for j in range(n) if adjacent(g, i, j)] for i in range(n)
        },
    )
    order = pynauty.canon_label(a)
    inv = [order.index(i) for i in range(n)]
    return graph(n, [(inv[i], inv[j]) for i, j in edges(g)]), inv


def catalogue(limit, three_leaves=False):
    trees = {0: [()], 1: [(0,)]}
    growth = {}
    for k in range(1, limit):
        trees[k + 1] = []
        indices = {}
        for i, t in enumerate(trees[k]):
            for a in range(k):
                extension = graph(k + 1, edges(t) + [(k, a)])
                if three_leaves and sum(r.bit_count() == 1 for r in extension) > 3:
                    continue
                new, perm = canon(extension)
                if new not in indices:
                    indices[new] = len(trees[k + 1])
                    trees[k + 1].append(new)
                growth[k, i, a] = indices[new], code(perm)

    return trees, growth


def packed(vals, start=0):
    if len(vals) <= 16:
        data = sum(v << (256 * i) for i, v in enumerate(vals))
        return f"((0x{data:x} >>> (256*(i-{start}))) % (2^256))"
    mid = len(vals) // 2
    return (
        f"(if i<{start + mid} then "
        + packed(vals[:mid], start)
        + " else "
        + packed(vals[mid:], start + mid)
        + ")"
    )
