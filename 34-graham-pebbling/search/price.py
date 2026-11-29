"""Separate violated pruned tree extensions at a fractional configuration."""

import random
import heapq
import numpy as np
from core_cover import factor_cores
from hunt_graphs import EDGES, product_graph


class Pricer:
    def __init__(self, r, count=768, *, detours=False, large=False):
        self.scale = 4096 if detours else 64
        rng = random.Random(20261128)
        adj = product_graph(EDGES[0], EDGES[0])
        a = factor_cores(EDGES[0], r // 8)
        b = factor_cores(EDGES[0], r % 8)
        cores = [
            tuple(i * 8 + j for i in x for j in y if i * 8 + j != r)
            for x in a
            for y in b
            if len(x) * len(y) > 1
        ]
        for x in a:
            if len(x) <= 3:
                cores.append(
                    tuple(i * 8 + j for i in x for j in range(8) if 8 * i + j != r)
                )
        for y in b:
            if len(y) <= 3:
                cores.append(
                    tuple(i * 8 + j for i in range(8) for j in y if 8 * i + j != r)
                )
        if large:
            from rooted_factors import product_subsets

            cores += [
                tuple(i * 8 + j for i in left for j in right if i * 8 + j != r)
                for left, right in product_subsets(1, 1, r // 8, r % 8)
            ]
        self.base = np.zeros((count, 64), dtype=bool)
        self.order = np.full((count, 64), r, dtype=int)
        self.parent = np.full((count, 64), r, dtype=int)
        for p in range(count):
            core = (rng.choice(adj[r]),) if p % 3 == 0 else rng.choice(cores)
            self.base[p, list(core)] = True
            seen = set(core) | {r}
            prev = set(core)
            order = []
            if detours and p % 2:
                best = {v: 0.0 for v in core}
                queue = [(0.0, v) for v in core]
                heapq.heapify(queue)
                while queue:
                    cost, u = heapq.heappop(queue)
                    if cost != best[u]:
                        continue
                    if u not in core:
                        order.append(u)
                    for v in adj[u]:
                        if v == r:
                            continue
                        cand = cost + 0.05 + rng.random() ** 2
                        if cand < best.get(v, float("inf")):
                            best[v] = cand
                            self.parent[p, v] = u
                            heapq.heappush(queue, (cand, v))
            else:
                while prev:
                    layer = {}
                    for v in range(64):
                        if v in seen:
                            continue
                        options = [u for u in adj[v] if u in prev]
                        if options:
                            layer[v] = rng.choice(options)
                    for v, parent in layer.items():
                        self.parent[p, v] = parent
                    order.extend(layer)
                    prev = set(layer)
                    seen.update(prev)
            self.order[p, : len(order)] = order
        self.r = r
        self.indices = np.arange(count)

    def price(self, x):
        gain = np.broadcast_to(x - 1, self.base.shape).copy()
        chosen = np.zeros(self.base.shape, dtype=bool)
        for v in self.order.T[::-1]:
            u = self.parent[self.indices, v]
            value = np.maximum(0, gain[self.indices, v])
            chosen[self.indices, v] = (value > 1e-8) & (v != self.r)
            gain[self.indices, u] += np.where(v != self.r, value / 2, 0)
        benefit = (gain * self.base).sum(axis=1)
        result = []
        for p in np.argsort(-benefit)[:35]:
            if benefit[p] < 1e-6:
                break
            w = self.scale * self.base[p].astype(int)
            for v in self.order[p]:
                if chosen[p, v]:
                    w[v] = w[self.parent[p, v]] // 2
            if w @ (x - 1) > 1e-6:
                result.append(w)
        return result
