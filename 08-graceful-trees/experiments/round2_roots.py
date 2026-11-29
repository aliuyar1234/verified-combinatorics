"""Construct and independently validate witnesses for the prescribed-zero tests."""
from collections import defaultdict
from functools import cache
from itertools import combinations_with_replacement, permutations, product

from pendant_census import rooted_labeling, check


def cut(f):
    if len(f) == 1:
        return 0
    c = max(min(x, y) for x, y in zip(f, f[1:]))
    if all(max(x, y) > c for x, y in zip(f, f[1:])):
        return c


def graceful_path(f):
    n = len(f)
    return (sorted(f) == list(range(n)) and
            sorted(abs(x-y) for x, y in zip(f, f[1:])) == list(range(1, n)))


@cache
def paths(n):
    """Keep one alpha path per (zero position, final label, cut) signature."""
    rows = {}

    def keep(f, c):
        signature = (f.index(0), f[-1], c)
        if signature not in rows:
            assert graceful_path(f) and cut(f) == c
            rows[signature] = f

    def variants(f, c):
        # Path reversal and the complement of all vertex labels.
        for g in (f, f[::-1]):
            keep(g, c)
            keep(tuple(n-1-x for x in g), n-2-c)

    if n == 1:
        keep((0,), 0)
    elif n <= 8:
        for f in permutations(range(n)):
            if graceful_path(f) and (c := cut(f)) is not None:
                keep(f, c)
    else:
        for m in range(1, n-1):
            for (_, end, c), f in paths(n-m).items():
                need = m+end-c-1 if end <= c else end-c-1
                # The bridge has weight m. The two paths use ranges of
                # weights above and below m, respectively.
                for inner_cut, g in starts(m).get(need, ()):
                    if m > 1 and (end <= c) == (need <= inner_cut):
                        continue
                    high_shift = tuple(x if x <= c else x+m for x in f)
                    h = high_shift + tuple(c+1+x for x in g)
                    new_cut = c + (int(end > c) if m == 1 else inner_cut+1)
                    variants(h, new_cut)
    if n == 13:
        # This middle zero is missed by the two-piece construction.
        edges = [(i, i+1) for i in range(n-1)]
        labels = rooted_labeling(edges, 6, accept=lambda g:
                                cut(tuple(g[i] for i in range(n))) is not None)
        f = tuple(labels[i] for i in range(n))
        variants(f, cut(f))
    return rows


@cache
def starts(n):
    indexed = defaultdict(dict)
    for (_, end, c), f in paths(n).items():
        indexed[end][c] = f[::-1]
    return {x: tuple(v.items()) for x, v in indexed.items()}


@cache
def ordinary_start(n, x):
    if not 0 <= x < n:
        return None
    if choices := starts(n).get(x):
        return choices[0][1]
    # Search paths directly, pruning repeated labels and repeated differences.
    def extend(seq, unused, used):
        if not unused:
            return seq
        for y in sorted(unused, key=lambda y: -abs(y-seq[-1])):
            w = abs(y-seq[-1])
            if w not in used:
                found = extend(seq+(y,), unused-{y}, used|{w})
                if found is not None:
                    return found
    f = extend((x,), set(range(n))-{x}, set())
    assert f is None or graceful_path(f)
    return f


@cache
def at_zero(n, root):
    return [(c, f) for (z, _, c), f in paths(n).items() if z == root]


def grafts(arms, root_arm, depth):
    """Number the hub 0, then the arms in order, outwards from the hub."""
    for added in range(3):
        if root_arm == added and depth:
            continue
        i, j = [i for i in range(3) if i != added]
        hub = arms[i]
        root = hub if not depth else hub + (depth if j == root_arm else -depth)
        m = arms[added]
        for c, f in at_zero(arms[i]+arms[j]+1, root):
            u = f[hub]
            start = m+u-c-1 if u <= c else u-c-1
            g = ordinary_start(m, start)
            if g is None:
                continue
            h = tuple(x if x <= c else x+m for x in f)
            legs = [None]*3
            legs[i], legs[j] = h[:hub][::-1], h[hub+1:]
            legs[added] = tuple(c+1+x for x in g)
            yield (h[hub], *sum(legs, ()))


def equal_arms(k):
    return (0, *( (i+1)*k-j//2 if j%2 == 0 else (2-i)*k+j//2+1
                  for i in range(3) for j in range(k)))


@cache
def alpha_cores(arms, root_arm, depth):
    edges = edges_of(arms)
    root = sum(arms[:root_arm])+depth if depth else 0
    found = {}

    def alpha_cut(f):
        c = max(min(f[u], f[v]) for u, v in edges)
        return c if all(max(f[u], f[v]) > c for u, v in edges) else None

    def add(f):
        if (c := alpha_cut(f)) is not None:
            tips = tuple(f[sum(arms[:i+1])] for i in range(3))
            found[(c, tips)] = f

    for f in grafts(arms, root_arm, depth):
        add(f)
    if sum(arms) <= 10:
        f = rooted_labeling(edges, root, accept=lambda g: alpha_cut(g) is not None)
        if f:
            add(tuple(f[i] for i in range(len(f))))
    return found


@cache
def tip_values(a, b, k):
    # A path along a and b, or a spider with an extra stump of length k.
    choices = {}
    if k == 0:
        for f in paths(a+b+1).values():
            choices[f[a]] = (f[a], *f[:a][::-1], *f[a+1:])
    else:
        arms = (a, b, k)
        for j, length in enumerate(arms):
            for d in range(length+1):
                for f in grafts(arms, j, d):
                    choices[f[-1]] = f
                    choices[len(f)-1-f[-1]] = tuple(len(f)-1-x for x in f)
    return choices


def split_long_arm(a, b, m, c):
    for k in range(m):
        q = a+b+k+1
        for cut_at, f in at_zero(m+c-k, m-1-k):
            u = f[0]
            start = q+u-cut_at-1 if u <= cut_at else u-cut_at-1
            if 0 <= start < q and (g := tip_values(a, b, k).get(start)):
                return tuple(cut_at+1+x for x in g) + tuple(
                    x if x <= cut_at else x+q for x in f)


def witness(arms, root_arm, depth):
    if depth == 0 and len(set(arms)) == 1:
        return equal_arms(arms[0])
    if f := next(grafts(arms, root_arm, depth), None):
        return f
    for j, length in enumerate(arms):
        for k in range(max(1, depth if j == root_arm else 1), length):
            small = (*arms[:j], k, *arms[j+1:])
            m = length-k
            for (c, tips), f in alpha_cores(small, root_arm, depth).items():
                u = tips[j]
                start = m+u-c-1 if u <= c else u-c-1
                g = ordinary_start(m, start)
                if g is not None:
                    h = tuple(x if x <= c else x+m for x in f)
                    pos = sum(small[:j+1])+1
                    return h[:pos] + tuple(c+1+x for x in g) + h[pos:]
    if root_arm == 2 and depth:
        if f := split_long_arm(arms[0], arms[1], depth, arms[2]-depth):
            return f
    if sum(arms) <= 18:
        root = sum(arms[:root_arm])+depth if depth else 0
        f = rooted_labeling(edges_of(arms), root)
        if f is not None:
            return tuple(f[i] for i in range(len(f)))


def edges_of(arms):
    edges = []
    for k in arms:
        start = len(edges)+1
        edges.extend(zip([0, *range(start, start+k-1)], range(start, start+k)))
    return edges


def validate(arms, root, f):
    check(dict(enumerate(f)), edges_of(arms), sum(arms)+1)
    assert f[root] == 0


def split_at_hub(a, b, m, c):
    q = a+b+1
    for cut_at, f in at_zero(m+c, m-1):
        u = f[0]
        value = q+u-cut_at-1 if u <= cut_at else u-cut_at-1
        if not 0 <= value < q:
            continue
        edges = [(i, i+1) for i in range(q-1)]
        g = rooted_labeling(edges, a, root_value=value)
        if g is not None:
            reordered = (g[a], *(g[i] for i in reversed(range(a))),
                         *(g[i] for i in range(a+1,q)))
            return tuple(cut_at+1+x for x in reordered) + tuple(
                x if x <= cut_at else x+q for x in f)


def main():
    failures = [(d, e) for d, e in product(range(21), repeat=2) if not at_zero(d+e+1, d)]
    print('A: 441 ordered pairs; missing', failures, flush=True)
    assert failures == [(2, 2)]
    misses = []
    for arms in combinations_with_replacement(range(1, 21), 3):
        f = witness(arms, 0, 0)
        if f is None:
            misses.append(arms)
        else:
            validate(arms, 0, f)
    assert not misses
    print('B: verified 1540 sorted triples, representing all 8000 ordered triples.', flush=True)
    failures = []
    for a, b in combinations_with_replacement(range(1, 16), 2):
        for m, c in product(range(1, 16), repeat=2):
            arms = (a, b, m+c)
            f = witness(arms, 2, m)
            if f is None:
                failures.append((a, b, m, c))
            else:
                validate(arms, a+b+m, f)
    assert (1, 1, 1, 2) in failures
    print('C: 27000 cases up to swapping a and b; graft misses', len(failures), flush=True)
    for a, b, m, c in failures:
        arms = (a, b, m+c)
        if (a, b, m, c) == (1, 1, 1, 2):
            assert rooted_labeling(edges_of(arms), a+b+m) is None
            print('C exhaustive obstruction:', (a, b, m, c), flush=True)
            continue
        f = split_at_hub(a, b, m, c)
        if f:
            validate(arms, a+b+m, f)
            print('C additional witness:', (a, b, m, c), f, flush=True)
        else:
            raise ValueError(('unresolved', a, b, m, c))

    print('C: 50624 of 50625 ordered cases verified; the exception is (1,1,1,2).')


if __name__ == '__main__':
    main()
