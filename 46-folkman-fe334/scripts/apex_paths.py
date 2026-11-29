"""Check the published apex neighborhood against a puncture, allowing translations."""

from collections import deque
from itertools import combinations
from candidates import graph
from fiber import orbits


def witnesses(vertices, triangles, edges, neighborhood):
    def index(a, b):
        lo, hi = sorted([a % 5, b % 5])
        return hi * (hi - 1) // 2 + lo

    triples = {}
    for tri in triangles:
        triples.setdefault(tuple(sorted(a % 5 for a in tri)), tri)
    # Listed representatives can omit triples equivalent by a translation.
    if len(triples) < 10:
        for a, b in edges:
            for c in vertices.intersection(neighbors[a], neighbors[b]):
                triples.setdefault(tuple(sorted(v % 5 for v in (a, b, c))), (a, b, c))
            if len(triples) == 10:
                break
    masks = [
        m
        for m in range(1024)
        if all(
            len({m >> index(a, b) & 1 for a, b in combinations(t, 2)}) > 1
            for t in triples
        )
    ]

    def route(mask, start):
        seen = {start: None}
        q = deque([start])
        goal = (start[0], 1 - start[1])
        while q:
            a, i = q.popleft()
            for b in sorted(neighborhood & neighbors[a]):
                dest = (b, 1 - i)
                if dest not in seen and (mask >> index(a, b)) & 1 == i:
                    seen[dest] = (a, i)
                    if dest == goal:
                        path = []
                        while dest != start:
                            path.append(dest)
                            dest = seen[dest]
                        return list(reversed(path))
                    q.append(dest)

    result = []
    for mask in masks:
        options = []
        for a in sorted(neighborhood):
            from_false = route(mask, (a, 0))
            if from_false:
                from_true = route(mask, (a, 1))
                if from_true:
                    options.append(
                        (len(from_false) + len(from_true), a, from_false, from_true)
                    )
        if not options:
            return None
        _, a, from_false, from_true = min(options)
        result.append((mask, a, from_false, from_true))
    return list(triples.values()), result


neighbors = graph("785")


def find(order, sep):
    vs, ts, es, _ = orbits(order, sep, audit=True, details=True)
    apex = graph("786")[-1]
    for shift in range(785):
        hood = vs & {(i + shift) % 785 for i in apex}
        if any(
            neighbors[a] & neighbors[b] & hood
            for a in hood
            for b in neighbors[a] & hood
        ):
            raise ValueError("triangle in apex neighborhood")
        paths = witnesses(vs, ts, es, hood)
        if paths:
            return shift, hood, paths
    raise ValueError("No translated apex found")


if __name__ == "__main__":
    import sys

    shift, hood, (tri, paths) = find(*map(int, sys.argv[1:]))
    print(
        "translation",
        shift,
        "degree",
        len(hood),
        "class triples",
        len(tri),
        "masks with paths",
        len(paths),
    )
