"""Enumerate triangle-free hosts and count six-position products independently."""

from functools import cache
from itertools import combinations, permutations, product

from ch_check import digits, encode, flag, pairs


@cache
def transport(n):
    """For each relabeling, tabulate its action on chunks of five ternary digits."""
    index = {pair: k for k, pair in enumerate(pairs(n))}
    result = []
    for perm in permutations(range(n)):
        weights = [None] * len(index)
        for k, (a, b) in enumerate(pairs(n)):
            i, j = perm[a], perm[b]
            weights[index[min(i, j), max(i, j)]] = (3**k, i > j)
        chunks = []
        for start in range(0, len(weights), 5):
            values = [0]
            for weight, reverse in weights[start : start + 5]:
                values = [
                    x + ((-d if reverse else d) % 3) * weight
                    for d in range(3)
                    for x in values
                ]
            chunks.append(values)
        result.append(chunks)
    return result


def orbit(n, h):
    chunks = transport(n)
    lo, middle, hi = h % 243, (h // 243) % 243, h // 59049
    if n == 6:
        return [a[lo] + b[middle] + c[hi] for a, b, c in chunks]
    if n >= 4:
        return [a[lo] + b[middle] for a, b in chunks]
    return [a[lo] for (a,) in chunks]


def hosts(n):
    if n == 2:
        yield from (0, 1)
        return
    seen = bytearray(3 ** len(pairs(n)))
    for parent in hosts(n - 1):
        old = digits(parent, n - 1)
        base = sum(old[i][j] * 3**k for k, (i, j) in enumerate(pairs(n)) if j < n - 1)
        place = [3**k for k, (i, j) in enumerate(pairs(n)) if j == n - 1]
        edges = [(i, j) for i in range(n - 1) for j in range(n - 1) if old[i][j] == 1]
        for rel in product(range(3), repeat=n - 1):
            h = base + sum(d * w for d, w in zip(rel, place, strict=True))
            if seen[h] or any(rel[i] == 2 and rel[j] == 1 for i, j in edges):
                continue
            labels = orbit(n, h)
            for code in labels:
                seen[code] = 1
            yield min(labels)


@cache
def marked(code):
    """Five-vertex canonical type and mask indices in that canonical labeling."""
    a = digits(code, 5)
    labels = [(encode(a, perm), perm) for perm in permutations(range(5))]
    typ = min(k for k, _ in labels)
    perms = [perm for k, perm in labels if k == typ]
    masks = [
        min(sum(1 << i for i, x in enumerate(perm) if m & (1 << x)) for perm in perms)
        for m in range(32)
    ]
    witnessed = [
        any(
            all(not (m & (1 << i)) or i == j or a[i][j] == 1 for i in range(5))
            for j in range(5)
        )
        for m in range(32)
    ]
    return typ, masks, witnessed


def linear_score(a, p, q, linear):
    score = 0
    for z in range(6):
        roots = tuple(i for i in range(6) if i != z)
        typ, masks, witnessed = marked(encode(a, roots))
        degree = [a[x][z] for x in roots]
        for i, v in enumerate(degree):
            score += linear.get((0, typ, masks[1 << i]), 0) * (q * (v == 1) - p)
        outgoing = sum(1 << i for i, v in enumerate(degree) if v == 1)
        incoming = sum(1 << i for i, v in enumerate(degree) if v == 2)
        for m in range(1, 32):
            if witnessed[m] and (m & outgoing) != m:
                score += linear.get((1, typ, masks[m]), 0) * (
                    q * (not (m & incoming)) - p
                )
    return score


def extract_tables(vertices):
    """Look up an ordered induced subgraph by three short ternary chunks."""
    places = {e: k for k, e in enumerate(pairs(6))}
    weights = [0] * 15
    for k, (i, j) in enumerate(combinations(vertices, 2)):
        weights[places[i, j]] = 3**k
    return [
        [
            sum(
                (code // 3**i % 3) * w for i, w in enumerate(weights[start : start + 5])
            )
            for code in range(243)
        ]
        for start in range(0, 15, 5)
    ]


def independent_scores(p, q, linear, gram):
    """Rebuild every host and evaluate its 720 orders without the search tables."""
    roots = [(0, 1), (0, 1, 2, 3)]
    flags = [
        (0, 1, 2),
        (3, 4, 5),
        (0, 1, 2, 3),
        (0, 1, 4, 5),
        (0, 1, 2, 3, 4),
        (0, 1, 2, 3, 5),
    ]
    tables = [extract_tables(v) for v in roots + flags]
    triple = [flag(x, 3, 0) for x in range(27)]
    pairflag = [flag(x, 4, 2) for x in range(729)]
    scores = {}
    for h in hosts(6):
        value = linear_score(digits(h, 6), p, q, linear)
        total = 0
        for code in orbit(6, h):
            x, y, z = code % 243, code // 243 % 243, code // 59049
            t2, t4, a, b, c, d, e, f = (
                lo[x] + mid[y] + hi[z] for lo, mid, hi in tables
            )
            for r, typ, i, j in (
                (0, 0, triple[a], triple[b]),
                (2, t2, pairflag[c], pairflag[d]),
                (4, t4, e, f),
            ):
                total += gram.get((r, typ, min(i, j), max(i, j)), 0)
        scores[h] = value + q * total
    if len(scores) != 6583:
        raise ValueError("incomplete six-host enumeration")
    return scores
