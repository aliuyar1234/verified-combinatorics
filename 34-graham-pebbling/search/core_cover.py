"""Upper-bound search by extending rooted products of small cycles and cliques."""

import argparse
import random

import numpy as np
from scipy.optimize import linprog

from hunt_graphs import EDGES, product_graph, distances


def factor_cores(edges, r):
    adj = [set() for _ in range(8)]
    for a, b in edges:
        adj[a - 1].add(b - 1)
        adj[b - 1].add(a - 1)
    cores = {(r,)}

    def extend(path):
        if len(path) > 1 and r in adj[path[-1]]:
            cores.add(tuple(sorted(path)))
        if len(path) == 5:
            return
        for v in adj[path[-1]].difference(path):
            extend(path + [v])

    extend([r])
    return sorted(cores)


def solve(
    r, rounds, limit=25, dest=None, bank=None, factors=(1, 1), star=False, large=False
):
    first, second = [EDGES[i - 1] for i in factors]
    adj = product_graph(first, second)
    rng = random.Random(20261128)
    left = factor_cores(first, r // 8)
    right = factor_cores(second, r % 8)
    cores = [
        tuple(i * 8 + j for i in a for j in b if i * 8 + j != r)
        for a in left
        for b in right
        if 1 < len(a) * len(b) <= limit
    ]
    if limit >= 8 and factors == (1, 1):
        for a, b in [(tuple(range(8)), b) for b in right if len(b) <= 3] + [
            (a, tuple(range(8))) for a in left if len(a) <= 3
        ]:
            if len(a) * len(b) <= limit:
                cores.append(tuple(i * 8 + j for i in a for j in b if i * 8 + j != r))
    if large:
        from rooted_factors import product_subsets

        cores.extend(
            tuple(i * 8 + j for i in a for j in b if i * 8 + j != r)
            for a, b in product_subsets(*factors, r // 8, r % 8)
        )
    if star:
        from rooted_factors import stars, two_sets

        # Every rooted substar is allowed. Singleton x H is also covered.
        for a, b in [
            (a, b)
            for a in stars(factors[0], r // 8)
            for b in two_sets(factors[1], r % 8)
        ] + [
            (a, b)
            for a in two_sets(factors[0], r // 8)
            for b in stars(factors[1], r % 8)
        ]:
            if len(a) * len(b) > 1:
                cores.append(tuple(i * 8 + j for i in a for j in b if i * 8 + j != r))
        cores = list(dict.fromkeys(cores))
    mixed = set()

    def mixed_cycles(path):
        last = path[-1]
        if len(path) > 1 and r in adj[last]:
            mixed.add(tuple(sorted(path[1:])))
        if len(path) >= min(limit, 5):
            return
        for v in adj[last]:
            if v not in path:
                mixed_cycles(path + [v])

    mixed_cycles([r])
    cores = list(dict.fromkeys(cores + sorted(mixed)))
    routes = []
    for core in cores:
        seen = set(core) | {r}
        levels = [list(core)]
        prev = set(core)
        while prev:
            layer = [
                (v, sorted(prev.intersection(adj[v])))
                for v in range(64)
                if v not in seen and prev.intersection(adj[v])
            ]
            if not layer:
                break
            levels.append(layer)
            prev = {v for v, _ in layer}
            seen.update(prev)
        routes.append((core, levels))
    mask = np.arange(64) != r
    columns = []
    for core, levels in routes:
        w = np.zeros(64)
        w[list(core)] = 1
        columns.append(w)
        full = w.copy()
        for level in levels[1:]:
            for v, p in level:
                full[v] = full[p[0]] / 2
        columns.append(full)
    dist = distances(adj, r)

    def paths(v, w):
        for u in adj[v]:
            if dist[u] != dist[v] + 1:
                continue
            new = w.copy()
            new[u] = 2 ** (1 - dist[u])
            columns.append(new)
            paths(u, new)

    paths(r, np.zeros(64))
    for rep in range(rounds):
        mat = np.array(columns)[:, mask]
        lp = linprog(mat.sum(axis=1), A_ub=-mat.T, b_ub=-np.ones(63), bounds=(0, None))
        if not lp.success:
            raise RuntimeError(lp.message)
        dual = np.zeros(64)
        dual[mask] = -lp.ineqlin.marginals - 1
        print(rep, "columns", len(columns), "ratio", lp.fun, flush=True)
        if dest:
            # Round upward to obtain an exact integer cover; independently
            # recompute its minimum coverage and total weight.
            scale = 10**7
            active = [
                (int(np.ceil(scale * x)), (w * 64).round().astype(int).tolist())
                for x, w in zip(lp.x, columns)
                if x > 0
            ]
            combined = [sum(k * w[v] for k, w in active) for v in range(64)]
            smallest = min(combined[v] for v in range(64) if v != r)
            if smallest > 0:
                import json
                from pathlib import Path

                Path(dest).write_text(
                    json.dumps(
                        {"root": r, "terms": active, "factors": factors},
                        separators=(",", ":"),
                    )
                    + "\n"
                )
                print("certificate", len(active), sum(combined), smallest, flush=True)
                if sum(combined) < 64 * smallest:
                    break
        additions = []
        for core, levels in routes:
            value = dual.copy()
            parent = {}
            for layer in reversed(levels[1:]):
                for v, available in layer:
                    if value[v] <= 1e-8:
                        continue
                    u = rng.choice(available)
                    value[u] += value[v] / 2
                    parent[v] = u
            benefit = sum(value[u] for u in core)
            if benefit <= 1e-7:
                continue
            w = np.zeros(64)
            w[list(core)] = 1
            for layer in levels[1:]:
                for v, _ in layer:
                    if v in parent:
                        w[v] = w[parent[v]] / 2
            additions.append((benefit, w))
        if not additions:
            break
        additions.sort(key=lambda v: -v[0])
        columns.extend(w for _, w in additions[:100])

    if bank:
        np.save(bank, np.rint(64 * np.array(columns)).astype(np.uint8))


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("root", type=int, choices=range(64))
    p.add_argument("--rounds", type=int, default=40)
    p.add_argument("--limit", type=int, default=25)
    p.add_argument("--certificate")
    p.add_argument("--bank")
    p.add_argument("--star", action="store_true")
    p.add_argument(
        "--large",
        action="store_true",
        help="Use C5 and complete bipartite product cores",
    )
    a = p.parse_args()
    solve(a.root, a.rounds, a.limit, a.certificate, a.bank, star=a.star, large=a.large)
