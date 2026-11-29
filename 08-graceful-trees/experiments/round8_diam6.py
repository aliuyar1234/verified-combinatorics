"""Test level transfers and one rooted alpha join independently on centered trees."""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from itertools import combinations
from random import Random

from round8_transfer import (Budget, diameter_six, edges, neighbors, replay,
                             size, subtree_finish, transfers, try_roots)
from pendant_census import rooted_labeling, SearchLimit


def checked(es, labels):
    q = len(es)
    assert sorted(labels.values()) == list(range(q + 1))
    assert sorted(abs(labels[u] - labels[v]) for u, v in es) == list(range(1, q + 1))


@cache
def alpha(t, limit=5000):
    es = edges(t)
    q = len(es)
    adj = neighbors(q + 1, es)
    us = adj[0]
    low = {0}.union(*(set(adj[u]) for u in us))
    cut = len(low) - 1
    if len(us) == 1:
        u = us[0]
        stars = [v for v in adj[u] if v != 0]
        active = [v for v in stars if len(adj[v]) > 1]
        if len(active) > 1:
            return 'impossible', None
        ordered = [v for v in stars if v not in active] + active
        f = {0: 0, u: q, **{v: i for i, v in enumerate(ordered, 1)}}
        f.update(zip((v for v in range(q+1) if v not in f), range(cut + 1, q)))
        checked(es, f)
        return 'yes', f
    f = {0: 0}
    used = {0}
    oriented = [(u, v) if u in low else (v, u) for u, v in es]
    visits = 0

    def search(d, todo):
        nonlocal visits
        visits += 1
        if visits > limit:
            raise Budget
        if not d:
            return f.copy()
        forced = {}
        for e in todo:
            u, v = oriented[e]
            if u in f and v in f:
                w = f[v] - f[u]
                if w in forced or w > d:
                    return None
                forced[w] = e
        if d in forced:
            return search(d-1, todo - {forced[d]})
        seen = set()
        for e in sorted(todo, key=lambda i: -sum(v in f for v in oriented[i])):
            u, v = oriented[e]
            # Unassigned pendant siblings have identical continuations.
            key = tuple(('leaf', adj[z][0]) if len(adj[z]) == 1 and z not in f
                        else ('v', z) for z in (u, v))
            if key in seen:
                continue
            seen.add(key)
            for x in range(max(0, cut + 1 - d), min(cut, q - d) + 1):
                if any((f[z] != a if z in f else a in used) for z, a in ((u, x), (v, x+d))):
                    continue
                new = {z: a for z, a in ((u, x), (v, x+d)) if z not in f}
                f.update(new)
                used.update(new.values())
                res = search(d - 1, todo - {e})
                if res is not None:
                    return res
                for z in new:
                    used.remove(f.pop(z))
        return None

    try:
        res = search(q, set(range(q)))
    except Budget:
        return 'budget', None
    if res is None:
        return 'impossible', None
    checked(es, res)
    assert all(res[u] <= cut < res[v] for u, v in oriented)
    return 'yes', res


def match_rooted(es, labeled):
    """Translate the transfer witness back to the input's depth-first vertex IDs."""
    def order(adj, v, p):
        children = sorted((order(adj, w, v) for w in adj[v] if w != p))
        return tuple(k for k, _ in children), [v] + [x for _, vs in children for x in vs]

    t, old = order(neighbors(len(es)+1, es), 0, -1)
    s, new = order(neighbors(len(es)+1, labeled), 0, -1)
    assert s == t
    return dict(zip(old, new))


@cache
def ordinary(t):
    es = edges(t)
    steps, _ = transfers(t, 300)
    if steps is not None:
        return 'yes', match_rooted(es, replay(len(es), steps))
    try:
        res = rooted_labeling(es, 0, budget=300)
    except SearchLimit:
        return 'budget', None
    return ('yes', res) if res is not None else ('impossible', None)


def joined(t, limit=5000):
    seen = set()
    unresolved = False
    for k in (1, 2):
        for ix in combinations(range(len(t)), k):
            a = tuple(t[i] for i in ix)
            b = tuple(s for i, s in enumerate(t) if i not in ix)
            if (a, b) in seen:
                continue
            seen.add((a, b))
            status, f = alpha(a, limit)
            if f is None:
                unresolved |= status == 'budget'
                continue
            if not b:
                return 'whole pair'
            status, g = ordinary(b)
            if g is None:
                unresolved |= status == 'budget'
                continue
            ae, be = edges(a), edges(b)
            cut = sum(map(len, a))
            q = len(ae)
            # Reverse each alpha interval, open a gap at its cut, then insert B.
            labels = {v: cut-x if x <= cut else q+1+cut-x+len(be) for v, x in f.items()}
            labels.update({q+v: cut+x for v, x in g.items() if v})
            rename = lambda v: q+v if v else 0
            checked(ae + [(rename(u), rename(v)) for u, v in be], labels)
            return 'single' if k == 1 else 'pair'
    return 'budget' if unresolved else 'exhausted'


def subdivided_double(t):
    if len(t) != 2 or any(child != ((),) for branch in t for child in branch):
        return False
    es = edges(t)
    adj = neighbors(len(es)+1, es)
    u, v = adj[0]
    q = len(es) // 2
    l = len(adj[v])-1
    def val(x, side):
        return 2*(q-x)+1 if side else 2*x
    # Vertex 0 is the midpoint of the original hub edge.
    f = {u: val(0, False), v: val(l+1, True), 0: val(l+1, False)}
    for hub, side, start in ((u, False, l+2), (v, True, 1)):
        for h, mid in enumerate((w for w in adj[hub] if w), start):
            end = next(w for w in adj[mid] if w != hub)
            f[mid], f[end] = val(h, side), val(h, not side)
    checked(es, f)
    return True


def ordered_blocks(t):
    queue = [t]
    es = []
    for i, children in enumerate(queue):
        for child in children:
            es.append((i, len(queue)))
            queue.append(child)
    q = len(es)
    last = max((i for i, children in enumerate(queue) if children), default=0)
    if not all(len(c) % 2 == 1 for c in queue[:last]):
        return False
    checked(es, {i: (i // 2 if i % 2 == 0 else q - i // 2) for i in range(q+1)})
    return True


def random_tree(n, rng):
    # Seed two full-depth arms and grow uniformly among vertices at depths 0..2.
    children = [[1, 4], [2], [3], [], [5], [6], []]
    depth = [0, 1, 2, 3, 1, 2, 3]
    for v in range(7, n):
        p = rng.choice([i for i, d in enumerate(depth) if d < 3])
        depth.append(depth[p] + 1)
        children[p].append(v)
        children.append([])
    def at(v):
        return tuple(sorted(at(w) for w in children[v]))
    return at(0)


def main():
    cli = ArgumentParser()
    cli.add_argument('--max-n', type=int, default=16)
    cli.add_argument('--budget', type=int, default=300)
    args = cli.parse_args()
    for n in range(7, args.max_n + 1):
        tcounts, jcounts, residual = Counter(), Counter(), []
        for t in diameter_six(n):
            tr, jo = try_roots(t, args.budget), joined(t)
            tcounts[tr] += 1
            jcounts[jo] += 1
            if tr != 'witness' and jo not in ('single', 'pair', 'whole pair'):
                stronger = try_roots(t, 30000) if tr == 'budget' else tr
                if stronger != tr:
                    tcounts[tr] -= 1
                    tcounts[stronger] += 1
                if stronger != 'witness':
                    retried = joined(t, 1000000) if jo == 'budget' else jo
                    if retried != jo:
                        jcounts[jo] -= 1
                        jcounts[retried] += 1
                    if retried not in ('single', 'pair', 'whole pair'):
                        residual.append((t, stronger, retried))
        print(n, 'transfers', dict(tcounts), 'joins', dict(jcounts),
              'uncovered', len(residual), 'shapes', residual, 'recovered by subtree transfer',
              sum(subtree_finish(t, 5000) for t, _, _ in residual),
              'subdivision', sum(subdivided_double(t) for t, _, _ in residual), flush=True)
    # Include two identical single-branch alpha obstructions even when no other
    # branch is left over for a join.
    a = (((),), ((),))
    print('two identical obstructed branches', alpha((a,))[0], alpha((a, a))[0])
    rng = Random(837)
    for t in [random_tree(n, rng) for n in (20, 40, 60, 80, 100)] + [
            (a,) * 16, ((((), ()),) * 3,) * 8, ((((),),) * 3,) * 9, ((((),),) * 16, (((),),) * 32)]:
        print('stress', size(t), 'transfers', try_roots(t, args.budget), 'join', joined(t), 'odd blocks', ordered_blocks(t),
              'subdivision', subdivided_double(t), flush=True)


if __name__ == '__main__':
    main()
