"""Generate trees around their unique center(s) and search ordered leaf transfers."""
from functools import cache
from itertools import combinations
from collections import Counter

from tree_census import code, neighbors


@cache
def size(tree):
    return 1 + sum(map(size, tree))


@cache
def rooted(n, height):
    """AHU tuples for all non-plane rooted trees of exactly n vertices, height <= h."""
    if n == 1:
        return ((),)
    if not height:
        return ()
    branches = [t for k in range(1, n) for t in rooted(k, height - 1)]
    return tuple(multisets(branches, n - 1))


def multisets(parts, total, start=0):
    if not total:
        yield ()
    for i in range(start, len(parts)):
        p = parts[i]
        if size(p) > total:
            break
        for tail in multisets(parts, total - size(p), i):
            yield (p,) + tail


def height(t):
    return 1 + max(map(height, t), default=-1)


def diameter_five(n):
    for a in range(3, n // 2 + 1):
        for l in rooted(a, 2):
            if height(l) != 2:
                continue
            for r in rooted(n - a, 2):
                if height(r) == 2 and (2 * a < n or l <= r):
                    yield l, r


def diameter_six(n):
    for t in rooted(n, 3):
        if sum(height(b) == 2 for b in t) >= 2:
            yield t


def edges(t):
    es = []

    def grow(parent, children):
        for child in children:
            v = len(es) + 1
            es.append((parent, v))
            grow(v, child)

    grow(0, t)
    return es


def rootings(es):
    adj = neighbors(len(es) + 1, es)

    def at(v, p):
        return tuple(sorted(at(w, v) for w in adj[v] if w != p))

    return list(dict.fromkeys(at(v, -1) for v in range(len(adj))))


class Budget(Exception):
    pass


def transfers(t, budget, finish=None):
    """One visit per internal vertex. Hand the remaining pool to the next vertex.

    Every reflected pair can be transferred separately (two singleton intervals);
    a midpoint can be transferred alone. Labels are their own vertex identifiers.
    """
    q = size(t) - 1
    used = 0

    def tick():
        nonlocal used
        used += 1
        if used > budget:
            raise Budget

    def place(labels, children):
        # Assign only internal children. Other held labels automatically become leaves.
        parts = sorted(Counter(c for c in children if c).items(), key=lambda p: -size(p[0]))

        def go(i, free, done):
            tick()
            if i == len(parts):
                yield done
                return
            child, count = parts[i]
            for group in combinations(free, count):
                yield from go(i + 1, tuple(x for x in free if x not in group),
                              done + tuple((x, child) for x in group))

        return go(0, tuple(sorted(labels)), ())

    def retained(a, b, pool, count):
        free = {x for x in pool if a + b - x in pool}
        forced = set(pool - free)
        if b in free:
            forced |= {b, a}
            free -= {a, b}
        mid = (a + b) // 2
        if mid in free and 2 * mid == a + b:
            free.remove(mid)
            if (count - len(forced)) % 2:
                forced.add(mid)
        need = count - len(forced)
        if need < 0 or need % 2:
            return
        pairs = sorted(x for x in free if 2 * x < a + b)
        for lo in combinations(pairs, need // 2):
            tick()
            yield forced.union(lo, (a + b - x for x in lo))

    def search(a, children, pending, pool, history):
        tick()
        count = len(children)
        if count == len(pool):
            if not pending and not any(children):
                if finish is None or finish(replay(q, history)):
                    return []
            return None
        known = dict(pending)
        destinations = list(known)
        if any(children):
            destinations += sorted(pool, reverse=a * 2 <= q)
        for b in destinations:
            tick()
            for hold in retained(a, b, pool, count):
                if b in pool and b not in hold:
                    continue
                for added in place(hold, children):
                    options = dict(pending + added)
                    if b not in options:
                        continue
                    target = options.pop(b)
                    moved = pool - hold
                    rest = search(b, target, tuple(options.items()), moved, history + [(a, b, moved)])
                    if rest is not None:
                        return [(a, b, moved)] + rest
        return None

    try:
        steps = search(0, t, (), frozenset(range(1, q + 1)), [])
    except Budget:
        return None, 'budget'
    if steps is None:
        return None, 'exhausted'
    es = replay(q, steps)
    assert sorted(abs(x - y) for x, y in es) == list(range(1, q + 1))
    assert code(neighbors(q + 1, es)) == code(neighbors(q + 1, edges(t)))
    return steps, 'witness'


def try_roots(t, budget):
    results = set()
    for root in rootings(edges(t)):
        steps, status = transfers(root, budget)
        if steps is not None:
            return status
        results.add(status)
    return 'budget' if 'budget' in results else 'exhausted'


def replay(q, steps):
    parents = {x: 0 for x in range(1, q + 1)}
    for a, b, moved in steps:
        assert a not in moved and b not in moved
        assert all(a + b - x in moved and parents[x] == a for x in moved)
        assert sorted(abs(a - x) for x in moved) == sorted(abs(b - x) for x in moved)
        for x in moved:
            parents[x] = b
    return list(parents.items())


def last_transfer(target_es):
    n = len(target_es) + 1
    target = code(neighbors(n, target_es))
    def finish(es):
        adj = neighbors(n, es)
        # Move one midpoint or a reflected pair of whole components across an edge.
        for a in range(n):
            for b in adj[a]:
                for x in adj[a]:
                    y = a + b - x
                    if y not in adj[a] or b in (x, y) or x > y:
                        continue
                    group = {x, y}
                    changed = [(b, v) if u == a and v in group else
                               (u, b) if v == a and u in group else (u, v) for u, v in es]
                    if code(neighbors(n, changed)) == target:
                        assert sorted(abs(u - v) for u, v in changed) == list(range(1, n))
                        return True
        return False

    return finish


def subtree_finish(t, budget):
    """Try precursors obtained by moving one or two components across an edge."""
    es = edges(t)
    n = 1 + len(es)
    adj = neighbors(n, es)
    finish = last_transfer(es)
    seen = set()
    for a in range(n):
        for b in adj[a]:
            for k in (1, 2):
                for group in combinations((x for x in adj[a] if x != b), k):
                    prev = [(b, v) if u == a and v in group else
                            (u, b) if v == a and u in group else (u, v) for u, v in es]
                    for candidate in rootings(prev):
                        if candidate in seen:
                            continue
                        seen.add(candidate)
                        steps, _ = transfers(candidate, budget, finish)
                        if steps is not None:
                            return True
    return False


def check_census(max_n=16):
    """Cross-check the two center generators by independent free-tree leaf insertion."""
    trees = {code([[]]): []}
    for n in range(1, max_n + 1):
        expected = {5: set(), 6: set()}
        following = {}
        for key, es in trees.items():
            adj = neighbors(n, es)
            def furthest(u):
                todo = [(u, -1, 0)]
                for v, p, depth in todo:
                    todo.extend((w, v, depth + 1) for w in adj[v] if w != p)
                v, _, depth = todo[-1]
                return v, depth
            diameter = furthest(furthest(0)[0])[1]
            if diameter in expected:
                expected[diameter].add(key)
            if n < max_n:
                for v in range(n):
                    new = es + [(v, n)]
                    following.setdefault(code(neighbors(n+1, new)), new)
        for d, candidates in ((5, (a+(b,) for a, b in diameter_five(n))),
                              (6, diameter_six(n))):
            keys = [code(neighbors(n, edges(t))) for t in candidates]
            assert len(keys) == len(set(keys)) and set(keys) == expected[d]
        print(n, len(trees), len(expected[5]), len(expected[6]), flush=True)
        trees = following


if __name__ == '__main__':
    check_census()
