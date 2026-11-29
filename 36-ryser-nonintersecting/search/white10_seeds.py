"""Enumerate White10 projected seeds by bipartite multigraph augmentation.

Quotient by label and row permutations and the swap of the two trailing parts.
The projected rows are (i,i,x,y) for the successive multiedges (x,y).
"""

import argparse
from collections import Counter
from itertools import combinations, product

import pynauty


def certificate(edges, nx, ny):
    # The two side markers force a single global swap, even across components.
    n = len(edges)
    offset = n + nx
    a = offset + ny
    b = a + 1
    adj = {i: [n + x, offset + y] for i, (x, y) in enumerate(edges)}
    adj[a] = list(range(n, offset))
    adj[b] = list(range(offset, a))
    colors = [set(range(n)), set(range(n, a)), {a, b}]
    return pynauty.certificate(pynauty.Graph(b + 1, adjacency_dict=adj, vertex_coloring=colors))


def extensions(edges, cap):
    nx = max((x for x, y in edges), default=-1) + 1
    ny = max((y for x, y in edges), default=-1) + 1
    facets = []
    for matching in combinations(set(edges), cap):
        xs, ys = (set(s) for s in zip(*matching))
        if len(xs) == len(ys) == cap:
            facets.append((xs, ys))
    for x, y in product(range(nx + 1), range(ny + 1)):
        if all(x in xs or y in ys for xs, ys in facets):
            added = (*edges, (x, y))
            yield certificate(added, max(nx, x + 1), max(ny, y + 1)), added


def seeds(n, cap):
    layer = [()]
    for i in range(n):
        nxt = {}
        for edges in layer:
            for key, added in extensions(edges, cap):
                nxt.setdefault(key, added)
        layer = nxt.values()
        print(f"length={i+1} seeds={len(layer)}", flush=True)
    return layer


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rows", type=int, default=10)
    parser.add_argument("--cap", type=int, default=3)
    parser.add_argument("--output")
    args = parser.parse_args()
    layer = seeds(args.rows, args.cap)
    if args.output:
        with open(args.output, "w") as out:
            for edges in layer:
                print(*(a for i, (x, y) in enumerate(edges) for a in (i, i, x, y)), file=out)
    if (args.rows, args.cap) == (10, 3):
        multiplicities = Counter(max(Counter(edges).values()) for edges in layer)
        print("max_parallel:", dict(sorted(multiplicities.items())))


if __name__ == "__main__":
    main()
