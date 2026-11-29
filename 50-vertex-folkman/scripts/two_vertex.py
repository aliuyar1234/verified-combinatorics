"""Search arbitrary new neighborhoods and all edges among new vertices."""

import argparse
import itertools
from pathlib import Path
from pysat.solvers import Cadical195


def search(rows, k, h, budget, fresh=2, conflicts=0):
    n = len(rows)
    new = tuple(range(n, n + fresh))
    pairs = [(i, j) for j in new for i in range(j)]
    var = {e: i + 1 for i, e in enumerate(pairs)}
    fixed = [list(itertools.combinations(range(n), s)) for s in range(h + 1)]
    for s in range(2, h + 1):
        fixed[s] = [
            t
            for t in fixed[s]
            if all(rows[i] >> j & 1 for i, j in itertools.combinations(t, 2))
        ]

    def cliques(size):
        for m in range(1, min(fresh, size) + 1):
            for extra in itertools.combinations(new, m):
                for core in fixed[size - m]:
                    vertices = core + extra
                    yield (
                        vertices,
                        [
                            var[e]
                            for e in itertools.combinations(vertices, 2)
                            if e[1] >= n
                        ],
                    )

    lit = lambda i, c: i * k + c + 1
    first_gate = (n + fresh) * k + 1
    with Cadical195() as candidates, Cadical195() as counter:
        for _, edges in cliques(h + 1):
            candidates.add_clause([-e for e in edges])
        for v in range(n + fresh):
            counter.add_clause([lit(v, c) for c in range(k)])
        for core in fixed[h]:
            for c in range(k):
                counter.add_clause([-lit(v, c) for v in core])
        counter.add_clause([lit(n, 0)])
        if k == 3:
            counter.add_clause([-lit(n + 1, 2)])
        possible = []
        for j, (vertices, edges) in enumerate(cliques(h)):
            active = len(var) + j + 1
            for e in edges:
                candidates.add_clause([-active, e])
            for c in range(k):
                counter.add_clause([-first_gate - j] + [-lit(v, c) for v in vertices])
            possible.append((vertices, edges, active))
        for rounds in range(budget):
            if conflicts:
                candidates.conf_budget(conflicts)
                feasible = candidates.solve_limited()
                if feasible is None:
                    return "conflict-budget", rounds, None
            else:
                feasible = candidates.solve()
            if not feasible:
                return "exhausted", rounds, None
            chosen = set(candidates.get_model())
            enabled = [
                first_gate + j
                for j, (_, edges, _) in enumerate(possible)
                if all(e in chosen for e in edges)
            ]
            if not counter.solve(assumptions=enabled):
                g = rows + [0] * fresh
                for (u, v), e in var.items():
                    if e in chosen:
                        g[u] |= 1 << v
                        g[v] |= 1 << u
                return "witness", rounds, g
            truth = set(counter.get_model())
            colors = [next(c for c in range(k) if lit(v, c) in truth) for v in range(n)]
            for assignment in itertools.product(range(k), repeat=fresh):
                full = colors + list(assignment)
                candidates.add_clause(
                    [
                        a
                        for vs, _, a in possible
                        if all(full[v] == full[vs[0]] for v in vs[1:])
                    ]
                )
    return "budget", budget, None


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("order", type=int, choices=(22, 23, 51))
    p.add_argument("offset", type=int)
    p.add_argument("step", type=int)
    p.add_argument("cases", type=int)
    p.add_argument("budget", type=int)
    p.add_argument("--fresh", type=int, choices=(2, 3), default=2)
    p.add_argument("--conflicts", type=int, default=0)
    args = p.parse_args()
    order = args.order
    name = "data/near22.txt" if order == 22 else f"data/graph{order}.txt"
    data = list(map(int, Path(name).read_text().split()))
    k, h, period = (3, 3, 17) if order == 51 else (2, 4, 1 if order == 22 else 23)
    shift = lambda v, r: v // period * period + (v + r) % period
    assert all(
        (data[i] >> j & 1) == (data[shift(i, 1)] >> shift(j, 1) & 1)
        for i, j in itertools.product(range(order), repeat=2)
    )
    canonical = lambda t: min(
        tuple(sorted(shift(v, r) for v in t)) for r in range(period)
    )
    reps = sorted(
        {
            canonical(t)
            for t in itertools.combinations(range(order), args.fresh + (order != 22))
        }
    )
    for omit in reps[args.offset :: args.step][: args.cases]:
        vs = [w for w in range(order) if w not in omit]
        rows = [sum((data[i] >> j & 1) << idx for idx, j in enumerate(vs)) for i in vs]
        status, rounds, g = search(rows, k, h, args.budget, args.fresh, args.conflicts)
        print(*omit, status, rounds, g or "", flush=True)
        if g:
            break
