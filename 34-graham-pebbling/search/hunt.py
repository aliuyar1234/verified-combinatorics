"""Try size-n configurations on a product, replaying every MILP success as legal moves."""

import argparse
import json
import random
from itertools import combinations_with_replacement

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csc_matrix

from hunt_graphs import EDGES, product_graph, distances


def legal_certificate(adj, config, r, seconds, requirements=False):
    arcs = [(v, u) for v, ns in enumerate(adj) for u in ns if v != r]
    idx = np.arange(len(arcs))
    src, dst = np.asarray(arcs).T
    data = np.r_[-2 * np.ones(len(arcs)), np.ones(len(arcs))]
    mat = csc_matrix(
        (data, (np.r_[src, dst], np.r_[idx, idx])), shape=(len(adj), len(arcs))
    )
    needs = -np.array(config)
    needs[r] += 1
    res = milp(
        np.ones(len(arcs)),
        integrality=np.ones(len(arcs)),
        bounds=Bounds(0, sum(config)),
        constraints=LinearConstraint(mat, needs, np.inf),
        options={"time_limit": seconds},
    )
    if res.x is None:
        return "infeasible" if res.status == 2 else "unknown"
    counts = [int(round(x)) for x in res.x]
    c = config.copy()
    required = [0] * len(adj)
    while not c[r]:
        old = sum(c)
        for i, (u, v) in enumerate(arcs):
            k = min(counts[i], c[u] // 2)
            if k > 0:
                required[u] = max(required[u], config[u] - c[u] + 2 * k)
                c[u] -= 2 * k
                c[v] += k
                counts[i] -= k
        if sum(c) == old:
            return "unknown"
    return required if requirements else "solved"


def trial(adj, r, iteration, rng):
    ds = distances(adj, r)
    n = len(adj)
    # Alternate sparse distant piles, mostly singletons cut off from the root,
    # and one large pile with auxiliary pebbles near that pile.
    far = [u for u in range(n) if ds[u] == max(ds)]
    s = rng.choice(far)
    c = [0] * n
    if iteration % 3 == 0:
        pool = [i for i in range(n) if ds[i] >= max(ds) - 1]
        support = rng.sample(pool, min(len(pool), rng.randint(5, 10)))
        for u in support:
            c[u] = 1
        for _ in range(n - sum(c)):
            c[rng.choice(support)] += 1
    elif iteration % 3 == 1:
        for i in range(n):
            if ds[i] > 1 and rng.random() < 0.8:
                c[i] = 1
        for _ in range(n - sum(c)):
            c[rng.choice(far)] += 1
    else:
        c[s] = rng.randint(n // 2, 3 * n // 4)
        near = [i for i, x in enumerate(distances(adj, s)) if 0 < x <= 2 and i != r]
        for _ in range(n - c[s]):
            c[rng.choice(near)] += 1
    return c


def sweep(a, b, repeats, seed, seconds):
    rng = random.Random(seed)
    adj = product_graph(a, b)
    counts = {"greedy": 0, "replay": 0, "unknown": 0, "infeasible": 0}
    for r in range(len(adj)):
        ds = distances(adj, r)
        order = sorted(range(len(adj)), key=ds.__getitem__, reverse=True)
        for rep in range(repeats):
            c = trial(adj, r, rep, rng)
            w = c.copy()
            for v in order[:-1]:
                targets = [u for u in adj[v] if ds[u] < ds[v]]
                u = max(targets, key=lambda u: (w[u] % 2, w[u]))
                w[u] += w[v] // 2
                w[v] %= 2
            if w[r]:
                counts["greedy"] += 1
                continue
            result = legal_certificate(adj, c, r, seconds)
            if result == "unknown":
                from trace import route_trace

                if route_trace(adj, c, r, ds, seed + r * repeats + rep) is not None:
                    result = "solved"
            counts["replay" if result == "solved" else result] += 1
            if result != "solved":
                print(
                    json.dumps({"root": r, "config": c, "status": result}), flush=True
                )
    return counts


def larger_lemke(n):
    # The maximal order-eight graph A: the four neighbors of x form a clique,
    # as do the two neighbors of v. Adjoin complete doppels of x (Theorem 4).
    a = {tuple(sorted(edge)) for edge in EDGES[0]}
    x = 5
    xn = {u if v == x else v for u, v in a if x in (u, v)}
    vn = {u if v == 2 else v for u, v in a if 2 in (u, v)}
    for group in (xn, vn):
        a.update((u, v) for u in group for v in group if u < v)
    for i in range(9, n + 1):
        a.update((u, i) for u in xn | {x} | set(range(9, i)))
    return sorted(a)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--repeats", type=int, default=3)
    p.add_argument("--seconds", type=float, default=8)
    p.add_argument("--larger", action="store_true")
    args = p.parse_args()
    if args.larger:
        for n in range(9, 15):
            for a in (EDGES[0], larger_lemke(n)):
                b = larger_lemke(n)
                print(
                    max(max(e) for e in a),
                    n,
                    sweep(a, b, args.repeats, 20261128 + n, args.seconds),
                    flush=True,
                )
        raise SystemExit
    for i, j in combinations_with_replacement(range(3), 2):
        print(
            i + 1,
            j + 1,
            sweep(EDGES[i], EDGES[j], args.repeats, 20261128 + 3 * i + j, args.seconds),
            flush=True,
        )
