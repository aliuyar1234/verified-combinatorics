"""Exact packing and cover numbers for the triangles on crossing clique bases."""

from functools import cache
from itertools import combinations, combinations_with_replacement
import sys


def types(k):
    a = k // 2
    return [
        s for s in range(1 << k) if s.bit_count() <= 4 and s & ((1 << a) - 1) and s >> a
    ]


def optima(k, centers):
    a = k // 2
    b = k - a
    all_edges = set()
    triangles = []
    for c, s in enumerate(centers):
        for i in range(a):
            for j in range(b):
                if s >> i & 1 and s >> (a + j) & 1:
                    t = (i * b + j, a * b + k * c + i, a * b + k * c + a + j)
                    triangles.append(t)
                    all_edges.update(t)
    hits = {
        e: sum(1 << t for t, tr in enumerate(triangles) if e in tr) for e in all_edges
    }
    conflicts = [hits[x] | hits[y] | hits[z] for x, y, z in triangles]

    @cache
    def pack(left):
        if not left:
            return 0
        i = (left & -left).bit_length() - 1
        return max(pack(left & (left - 1)), 1 + pack(left & ~conflicts[i]))

    @cache
    def cover(left):
        if not left:
            return 0
        return 1 + min(
            cover(left & ~hits[e]) for e in triangles[(left & -left).bit_length() - 1]
        )

    full = (1 << len(triangles)) - 1
    return pack(full), cover(full)


def local_matching_test():
    """Measure the residual vertex cover after a maximal or maximum matching."""
    edges = list(combinations(range(4), 2))
    totals = [0, 0]
    failures = [0, 0]
    for graph in range(1 << 6):
        matchings = []
        for mask in range(1 << 6):
            if mask & graph != mask:
                continue
            used = [x for i, edge in enumerate(edges) if mask >> i & 1 for x in edge]
            if len(used) == len(set(used)):
                matchings.append(mask)
        maximum = max(mask.bit_count() for mask in matchings)
        for mask in matchings:
            if any(mask != other and mask & other == mask for other in matchings):
                continue
            remaining = [
                edge for i, edge in enumerate(edges) if (graph ^ mask) >> i & 1
            ]
            cost = min(
                s.bit_count()
                for s in range(16)
                if all(s >> a & 1 or s >> b & 1 for a, b in remaining)
            )
            for i, eligible in enumerate([mask.bit_count() == maximum, True]):
                if eligible:
                    totals[i] += 1
                    failures[i] += int(cost > mask.bit_count())
    print("local tests (maximum, maximal):", totals, "failures:", failures, flush=True)


def other_cuts(k, centers):
    for side in combinations(range(k), k // 2):
        labels = side + tuple(i for i in range(k) if i not in side)
        relabeled = [
            sum(1 << j for j, i in enumerate(labels) if s >> i & 1) for s in centers
        ]
        print("cut", side, "packing/cover", optima(k, relabeled))


def search(max_order, criterion):
    count = 0
    for n in range(4, max_order + 1):
        for k in range(4, n - 1):
            # With at most one center this is ordinary bipartite matching.
            for centers in combinations_with_replacement(types(k), n - k):
                count += 1
                nu, tau = optima(k, centers)
                m = k * (k - 1) // 2
                q = m - (k // 2) * (k - k // 2)
                gap = (
                    nu < tau
                    if criterion == "crossing"
                    else min(m, q + tau) > 2 * ((q + nu + 1) // 2)
                )
                if gap:
                    print(
                        f"first {criterion} gap: total={n} clique={k} centers={centers} packing={nu} cover={tau} tested={count}"
                    )
                    other_cuts(k, centers)
                    return
        print(
            f"total <= {n}: {count} active-center multisets, no {criterion} gap",
            flush=True,
        )


if __name__ == "__main__":
    local_matching_test()
    criterion = sys.argv[2] if len(sys.argv) > 2 else "crossing"
    if criterion not in ("crossing", "egp"):
        raise SystemExit("expected crossing or egp")
    search(int(sys.argv[1]), criterion)
