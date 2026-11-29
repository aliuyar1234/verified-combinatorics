"""Extract a replayable subconfiguration and move trace for one target."""

import random


def trim(moves, r, n):
    need = [0] * n
    need[r] = 1
    trace = []
    for u, v, k in reversed(moves):
        take = min(need[v], k)
        if take:
            need[v] -= take
            need[u] += 2 * take
            trace.append([u, v, take])
    return need, list(reversed(trace))


def route_trace(adj, stock, r, dist, seed):
    rng = random.Random(seed)
    best = None
    parent_options = [[u for u in adj[v] if dist[u] < dist[v]] for v in range(len(adj))]
    order = sorted(range(len(adj)), key=dist.__getitem__, reverse=True)
    for trial in range(30):
        moves = []
        c = stock.copy()
        for v in order[:-1]:
            ns = parent_options[v]
            k = c[v] // 2
            while k:
                u = max(
                    ns, key=lambda u: ((c[u] % 2 if trial % 3 else 0), rng.random())
                )
                take = k if trial % 2 == 0 else rng.randint(1, k)
                c[u] += take
                c[v] -= 2 * take
                k -= take
                moves.append((v, u, take))
        if c[r]:
            need, trace = trim(moves, r, len(adj))
            assert all(x <= y for x, y in zip(need, stock))
            score = (sum(x > 0 for x in need), sum(need))
            if best is None or score < best[0]:
                best = (score, need, trace)
    return best[1:] if best else None


def exact_trace(adj, stock, root):
    """Solve the integer arc-balance model, then replay the moves on actual stock."""
    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, milp
    from scipy.sparse import csc_matrix

    n = len(stock)
    arcs = [(u, v) for u in range(n) for v in adj[u]]
    mat = np.zeros((n, len(arcs)))
    for j, (u, v) in enumerate(arcs):
        mat[u, j], mat[v, j] = -2, 1
    lower = -np.array(stock)
    lower[root] += 1
    # Minimizing the number of moves removes cycles in the integral solution.
    result = milp(
        np.ones(len(arcs)),
        integrality=np.ones(len(arcs)),
        bounds=Bounds(0, sum(stock)),
        constraints=LinearConstraint(csc_matrix(mat), lower, np.inf),
    )
    if result.status == 2:
        return None
    if not result.success:
        raise RuntimeError(result.message)
    counts = np.rint(result.x).astype(int).tolist()
    c = list(stock)
    played = []
    while not c[root]:
        for j, (u, v) in enumerate(arcs):
            take = min(counts[j], c[u] // 2)
            if take:
                counts[j] -= take
                c[u] -= 2 * take
                c[v] += take
                played.append([u, v, take])
                break
        else:
            raise RuntimeError("Arc solution failed legal replay")
    return trim(played, root, n)
