"""Check individual core shapes, every fringe edge, and the cover by integer arithmetic."""

import argparse
import itertools
import json
from pathlib import Path

from hunt_graphs import EDGES, product_graph


def valid_core(group_a, group_b, edges_a, edges_b):
    def kind(group, edges):
        if len(group) == 8:
            return "lemke" if edges == EDGES[0] else None
        if len(group) > 5:
            return None
        E = {frozenset(pair) for pair in edges}
        if len(group) == 1:
            return "clique"
        vertices = [v + 1 for v in group]
        if all(frozenset(pair) in E for pair in itertools.combinations(vertices, 2)):
            return "clique"
        for path in itertools.permutations(vertices):
            if all(frozenset((v, w)) in E for v, w in zip(path, path[1:] + path[:1])):
                return "cycle"
        return None

    ka, kb = kind(group_a, edges_a), kind(group_b, edges_b)
    # Lengths 3,4,5 have pebbling number equal to order. These product
    # families use Chung, Herscovici, and Gao–Yin as detailed in RESULTS.
    if not ka or not kb:
        return False
    if ka == "lemke":
        return kb == "clique"
    if kb == "lemke":
        return ka == "clique"
    return True


def check_weight(r, w, a=1, b=1):
    first, second = EDGES[a - 1], EDGES[b - 1]
    adj = product_graph(first, second)
    assert len(w) == 64 and w[r] == 0
    peak = max(w)
    assert peak > 0 and all(type(x) is int and x >= 0 for x in w)
    core = {v for v, x in enumerate(w) if x == peak} | {r}
    rows = {v // 8 for v in core}
    cols = {v % 8 for v in core}
    rectangle = len(core) == len(rows) * len(cols) and valid_core(
        rows, cols, first, second
    )
    small_cycle = len(core) <= 5 and any(
        all(y in adj[x] for x, y in zip((r,) + p, p + (r,)))
        for p in itertools.permutations(core - {r})
    )
    if not rectangle and not small_cycle:
        from rooted_factors import all_two, large_product_factor, rooted_two

        def centered(group, x, edges):
            return all(
                y == x or (y + 1, x + 1) in edges or (x + 1, y + 1) in edges
                for y in group
            )

        assert len(core) == len(rows) * len(cols)
        assert (
            (
                centered(rows, r // 8, first)
                and (
                    (b == 1 and len(cols) == 8)
                    or rooted_two(b, sum(1 << j for j in cols), r % 8)
                )
            )
            or (
                centered(cols, r % 8, second)
                and (
                    (a == 1 and len(rows) == 8)
                    or rooted_two(a, sum(1 << i for i in rows), r // 8)
                )
            )
            or (
                large_product_factor(a, tuple(sorted(rows)))
                and all_two(b, sum(1 << j for j in cols))
            )
            or (
                large_product_factor(b, tuple(sorted(cols)))
                and all_two(a, sum(1 << i for i in rows))
            )
        )
    for v, x in enumerate(w):
        if 0 < x < peak:
            assert any(w[p] >= 2 * x for p in adj[v])


def check_data(data):
    r = data["root"]
    a, b = data.get("factors", [1, 1])
    combined = [0] * 64
    for k, w in data["terms"]:
        assert type(k) is int and k > 0
        check_weight(r, w, a, b)
        for v, x in enumerate(w):
            combined[v] += k * x
    floor = min(combined[v] for v in range(64) if v != r)
    assert floor > 0
    return r, 1 + sum(combined) // floor, sum(combined), floor


def check(path):
    return check_data(json.loads(Path(path).read_text()))


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("files", nargs="+")
    args = p.parse_args()
    for path in args.files:
        print(*check(path))
