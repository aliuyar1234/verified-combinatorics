"""Necessary row and column constraints from supplementing Class-0 fibers."""

from functools import cache
from itertools import combinations_with_replacement

import numpy as np


def factor_adj(edges):
    adj = [[] for _ in range(8)]
    for u, v in edges:
        adj[u - 1].append(v - 1)
        adj[v - 1].append(u - 1)
    return adj


def demands(adj, r):
    @cache
    def can(c):
        if c[r]:
            return True
        for u, k in enumerate(c):
            if k < 2:
                continue
            for v in adj[u]:
                nxt = list(c)
                nxt[u] -= 2
                nxt[v] += 1
                if can(tuple(nxt)):
                    return True
        return False

    out = []
    for k in range(1, 9):
        for tup in combinations_with_replacement(range(8), k):
            c = tuple(tup.count(i) for i in range(8))
            if can(c) and all(
                not can(tuple(x - (i == v) for i, x in enumerate(c))) for v in set(tup)
            ):
                out.append(c)
    return np.array(out)
