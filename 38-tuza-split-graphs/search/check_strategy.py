"""Check the explicit witness stream emitted by strategy.cpp, including dominance."""

from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path
import sys


def check(k, path):
    edges = list(combinations(range(k), 2))
    m = len(edges)
    full = (1 << m) - 1
    vertices = (1 << k) - 1
    endpoints = [(1 << a) | (1 << b) for a, b in edges]
    induced = [
        sum(1 << i for i, e in enumerate(endpoints) if e & s == e)
        for s in range(vertices + 1)
    ]
    triangles = [induced[s] for s in range(vertices + 1) if s.bit_count() == 3]
    cross = sum(1 << i for i, (a, b) in enumerate(edges) if a < k // 2 <= b)
    index = {e: i for i, e in enumerate(edges)}
    maps = []
    for left, right in product(
        permutations(range(k // 2)), permutations(range(k // 2, k))
    ):
        p = left + right
        maps.append([1 << index[tuple(sorted((p[a], p[b])))] for a, b in edges])

    @cache
    def relabel(h, pi):
        return sum(bit for i, bit in enumerate(maps[pi]) if h >> i & 1)

    @cache
    def matching(mask):
        touched = 0
        for i, base in enumerate(endpoints):
            if mask >> i & 1:
                if touched & base:
                    return False
                touched |= base
        return 0 < mask <= full

    nodes = []
    remaining = set()
    count = 0
    for line in path.open():
        kind, *fields = line.split()
        args = list(map(int, fields))
        if kind == "N":
            assert not remaining
            node, h, cap, first, second, cover, length, *packing = args
            assert node == len(nodes) and 0 <= h <= full and 0 <= cap <= k
            assert min(first, second, cover) >= 0 and cover & ~h == 0
            assert len(packing) == length
            used = 0
            for t in packing:
                assert t in triangles and t & h == t and used & t == 0
                used |= t
            budget = 2 * (m - h.bit_count() + length)
            high = budget >= m
            nodes.append((h, cap, first, second, high))
            if not high:
                assert all(t & h != t or t & cover for t in triangles)
                assert min(first + cover.bit_count(), second) <= budget
                remaining = {
                    s
                    for s, local in enumerate(induced)
                    if s.bit_count() <= cap and local & h
                }
        elif kind == "M":
            mm, one, two, pi, child, *subsets = args
            assert matching(mm) and 0 <= child < node and 0 <= pi < len(maps)
            ch, cd, cf, cs, saturated = nodes[child]
            assert ch == relabel(h ^ mm, pi)
            assert saturated or (
                cf >= first + mm.bit_count() + one.bit_count()
                and cs >= second + (mm & cross).bit_count() + two.bit_count()
            )
            for s in subsets:
                remaining.remove(s)
                local = h & induced[s]
                assert mm & local == mm and (one | two) & ~s == 0
                assert not (local ^ mm) & induced[vertices ^ one]
                assert not (local ^ mm) & cross & induced[vertices ^ two]
                assert saturated or cd >= s.bit_count()
                count += 1
        else:
            raise ValueError(kind)
    assert not remaining and nodes[-1][:4] == (full, k, 0, m - cross.bit_count())
    print(
        f"order {k}: {len(nodes)} reachable records, {count} labeled replies verified"
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run with Python assertions enabled")
    check(int(sys.argv[1]), Path(sys.argv[2]))
