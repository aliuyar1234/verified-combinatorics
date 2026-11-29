"""Exact rooted Class-0 and two-pebbling checks for a small induced graph."""

from functools import cache
from itertools import combinations

from hunt_graphs import EDGES, distances


@cache
def rooted_two(graph, mask, root):
    verts = [i for i in range(8) if (mask >> i) & 1]
    n = len(verts)
    r = verts.index(root)
    adj = [[] for _ in verts]
    for x, y in EDGES[graph - 1]:
        if x - 1 in verts and y - 1 in verts:
            i, j = verts.index(x - 1), verts.index(y - 1)
            adj[i].append(j)
            adj[j].append(i)
    d = distances(adj, r)
    if min(d) < 0 or (1 << max(d)) > n:
        return False

    def universal(t):
        @cache
        def can(c):
            if any(k >= t * (1 << dv) for k, dv in zip(c, d)):
                return True
            for close in (True, False):
                for u, k in enumerate(c):
                    if k < 2:
                        continue
                    for v in adj[u]:
                        if (d[v] < d[u]) != close:
                            continue
                        a = list(c)
                        a[u] -= 2
                        a[v] += 1
                        if can(tuple(a)):
                            return True
            return False

        conf = [0] * n

        def enumerate_at(i, left, q):
            if q > n - i or q > left:
                return True
            if i == n:
                return left != 0 or q != 0 or can(tuple(conf))
            for k in range(min(left, t * (1 << d[i]) - 1) + 1):
                if k and not q:
                    break
                conf[i] = k
                if not enumerate_at(i + 1, left - k, q - (k != 0)):
                    return False
            return True

        ok = all(
            enumerate_at(0, n if t == 1 else 2 * n + 1 - q, q) for q in range(1, n + 1)
        )
        can.cache_clear()
        return ok

    return universal(1) and universal(2)


def stars(graph, r):
    near = [
        b - 1 if a - 1 == r else a - 1
        for a, b in EDGES[graph - 1]
        if r in (a - 1, b - 1)
    ]
    return [
        tuple(sorted((r,) + s))
        for k in range(len(near) + 1)
        for s in combinations(near, k)
    ]


def two_sets(graph, r):
    return [
        tuple(i for i in range(8) if mask >> i & 1)
        for mask in range(1, 256)
        if mask >> r & 1 and rooted_two(graph, mask, r)
    ]


@cache
def all_two(graph, mask):
    """Class 0 and Chung's two-pebbling property at every vertex of this subgraph."""
    return all(rooted_two(graph, mask, r) for r in range(8) if mask >> r & 1)


@cache
def large_product_factor(graph, group):
    """Spanning 5-cycle or complete bipartite graph with both parts of size at least two."""
    from itertools import permutations

    edge = {frozenset((a - 1, b - 1)) for a, b in EDGES[graph - 1]}
    if len(group) == 5 and any(
        all(frozenset((a, b)) in edge for a, b in zip(path, path[1:] + path[:1]))
        for path in permutations(group)
    ):
        return True
    # Smaller sides of size two or more guarantee the bipartite graph is Class 0.
    return any(
        all(frozenset((a, b)) in edge for a in part for b in group if b not in part)
        for size in range(2, len(group) // 2 + 1)
        for part in combinations(group, size)
    )


@cache
def product_subsets(graph_a, graph_b, x, y):
    """Rectangles supplied by C5 or complete bipartite product theorems."""
    groups = [tuple(i for i in range(8) if mask >> i & 1) for mask in range(1, 256)]

    def factors(graph, root):
        inside = [group for group in groups if root in group and len(group) >= 4]
        shapes = [group for group in inside if large_product_factor(graph, group)]
        partners = [
            group for group in inside if all_two(graph, sum(1 << v for v in group))
        ]
        return shapes, partners

    a, h = factors(graph_a, x)
    b, k = factors(graph_b, y)
    cores = {(left, right) for left in a for right in k} | {
        (left, right) for left in h for right in b
    }
    whole = tuple(range(8))
    if graph_b == 1:
        cores.update((left, whole) for left in stars(graph_a, x))
    if graph_a == 1:
        cores.update((whole, right) for right in stars(graph_b, y))
    return sorted(cores)
