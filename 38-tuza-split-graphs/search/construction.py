"""Construct and independently check a Tuza certificate using a matching of centers to bases."""
from collections import deque
from itertools import combinations
import json
import sys

import numpy as np

from hunt import cuts


def matching_and_cover(choices):
    # Follow alternating paths from every unmatched center. The reachable sets
    # also give a vertex cover when no more augmentations are possible.
    owner = {}
    assigned = {}
    while True:
        left = set(range(len(choices))) - assigned.keys()
        queue = deque(sorted(left))
        pred = {}
        end = None
        while queue and end is None:
            x = queue.popleft()
            for e in choices[x]:
                if e in pred or assigned.get(x) == e:
                    continue
                pred[e] = x
                if e not in owner:
                    end = e
                    break
                y = owner[e]
                if y not in left:
                    left.add(y)
                    queue.append(y)
        if end is None:
            centers = sorted(set(range(len(choices))) - left)
            bases = set(pred)
            assert len(centers) + len(bases) == len(assigned)
            assert all(x in centers or set(row) <= bases for x, row in enumerate(choices))
            return assigned, centers, bases
        while end is not None:
            x = pred[end]
            old = assigned.get(x)
            assigned[x] = end
            owner[end] = x
            end = old


def decompose(vertices, edges):
    """Return disjoint triangles leaving at most floor(n²/4) total pieces."""
    if not vertices:
        return []
    adj = {x: set() for x in vertices}
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    x = min(vertices, key=lambda v: (len(adj[v]), v))
    remaining = [v for v in vertices if v != x]
    rest_edges = {e for e in edges if x not in e}
    needed = max(0, len(adj[x]) - len(vertices)//2)
    chosen = []
    available = set(adj[x])
    for a, b in sorted(rest_edges):
        if len(chosen) == needed:
            break
        if a in available and b in available:
            available.difference_update((a, b))
            rest_edges.remove((a, b))
            chosen.append(tuple(sorted((a, b, x))))
    assert len(chosen) == needed
    packing = chosen + decompose(remaining, rest_edges)
    assert len(edges) - 2*len(packing) <= len(vertices)**2//4
    return packing


def construct(k, groups):
    choices = [list(combinations(group, 2)) for group in groups]
    assigned, centers, bases = matching_and_cover(choices)
    clique = set(combinations(range(k), 2))
    triangles = [(*e, k+x) for x, e in assigned.items()]
    triangles += decompose(list(range(k)), clique - set(assigned.values()))

    # One balanced cut suffices for the degree-three theorem at every order.
    # For small cliques we can also optimize the cut to help other instances.
    if k > 16:
        mask = (1 << (k // 2)) - 1
    else:
        masks, internal = cuts(k)
        # Even unbalanced cuts are valid. Costs include each selected base only
        # when the cut has not already paid for it.
        costs = internal.copy()
        for a, b in bases:
            costs += ((masks >> a) ^ (masks >> b)) & 1
        for x in centers:
            group = groups[x]
            count = np.bitwise_count(masks & sum(1 << v for v in group)).astype(np.int32)
            costs += np.minimum(count, len(group) - count)
        mask = int(masks[costs.argmin()])
    def side(v):
        return (mask >> v) & 1
    cover = {e for e in clique if side(e[0]) == side(e[1])} | bases
    for x in centers:
        a = [v for v in groups[x] if side(v)]
        b = [v for v in groups[x] if not side(v)]
        cover.update((v, k+x) for v in min((a,b), key=len))
    return triangles, cover


def verify(k, groups, packing, cover):
    clique = set(combinations(range(k), 2))
    edges = clique | {(v, k+x) for x, group in enumerate(groups) for v in group}
    assert cover <= edges
    triangles = set(combinations(range(k), 3))
    for x, group in enumerate(groups):
        triangles.update((*e, k+x) for e in combinations(group, 2))
    assert set(packing) <= triangles
    used = set()
    for t in packing:
        es = set(combinations(t, 2))
        assert used.isdisjoint(es)
        used.update(es)
    assert all(any(e in cover for e in combinations(t, 2)) for t in triangles)


if __name__ == '__main__':
    for line in sys.stdin:
        row = json.loads(line)
        k, groups = row['k'], row['groups']
        pack, cover = construct(k, groups)
        verify(k, groups, pack, cover)
        print(json.dumps(dict(k=k, name=row.get('name'), packing=pack, cover=sorted(cover),
                              fits=len(cover) <= 2*len(pack))))
