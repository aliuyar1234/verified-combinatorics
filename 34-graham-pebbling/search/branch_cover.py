"""Build an integer-checkable box-splitting certificate from weight inequalities."""

import argparse
import json
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix


def branch(weights, root, goal, limit, output, adj=None, strong=False):
    weights = np.unique(weights, axis=0).astype(np.int64)
    n = weights.shape[1]
    costs = weights.sum(axis=1)
    mat = csc_matrix(weights)
    nodes = []
    leaves = []
    current = 0
    traces = []
    if adj:
        from hunt_graphs import distances
        from trace import exact_trace, route_trace

        dist = distances(adj, root)

    def visit(lo, hi):
        nonlocal current
        current += 1
        if current % 1000 == 0:
            print("nodes", current, flush=True)
        if current > limit:
            raise RuntimeError("node limit")
        # All rows are nonnegative; an infeasible box violates a row at lo.
        lp = linprog(
            -np.ones(n),
            A_ub=mat,
            b_ub=costs,
            bounds=list(zip(lo, hi)),
            method="highs-ds",
        )
        if lp.status == 2:
            cs = weights @ lo
            if max(cs - costs) <= 0:
                raise RuntimeError("nonnegative rows should be feasible at lo")
            i = int(np.argmax(cs - costs))
            mul = np.zeros(len(weights), dtype=np.int64)
            mul[i] = 1 + n * goal
            scale = 1
        elif lp.success and -lp.fun < goal - 1e-7:
            scale = 100000000000
            mul = np.maximum(0, np.rint(-lp.ineqlin.marginals * scale)).astype(np.int64)
        elif lp.success:
            x = lp.x
            stock = np.floor(x + 1e-7).astype(int).tolist()
            witness = route_trace(adj, stock, root, dist, current) if adj else None
            if adj and witness is None and np.max(np.abs(x - np.rint(x))) < 1e-7:
                witness = exact_trace(adj, stock, root)
            if witness:
                need, trace = witness
                indices = [v for v, k in enumerate(need) if k > lo[v]]
                indices.sort(key=lambda v: -need[v])
                # Partition by the first unsatisfied requirement; the final
                # remaining box can replay the trace from the lower corner.
                branches = []
                raised = lo.copy()
                for v in indices:
                    top = hi.copy()
                    top[v] = need[v] - 1
                    branches.append((v, int(top[v]), visit(raised, top)))
                    raised[v] = need[v]
                traces.append(trace)
                nodes.append(["solve", len(traces) - 1])
                right = len(nodes) - 1
                for v, cut, left in reversed(branches):
                    nodes.append([v, cut, left, right])
                    right = len(nodes) - 1
                return right
            fraction = np.abs(x - np.rint(x))
            v = int(np.argmax(fraction))
            if fraction[v] < 1e-7:
                print("uncovered", x.round().astype(int).tolist(), flush=True)
                raise RuntimeError("integer placement")
            if strong:
                best = (float("inf"), float("inf"))
                for u in np.flatnonzero(fraction > 1e-5):
                    cut = int(np.floor(x[u]))
                    a = hi.copy()
                    a[u] = cut
                    b = lo.copy()
                    b[u] = cut + 1
                    scores = []
                    for lower_endpoint, h in [(lo, a), (b, hi)]:
                        t = linprog(
                            -np.ones(n),
                            A_ub=mat,
                            b_ub=costs,
                            bounds=list(zip(lower_endpoint, h)),
                            method="highs-ds",
                        )
                        scores.append(-t.fun if t.success else -1)
                    score = (
                        sum(z >= goal - 1e-7 for z in scores),
                        max(scores) + 0.01 * min(scores),
                    )
                    if score < best:
                        best = score
                        v = int(u)
                    if score[0] == 0:
                        break
            mid = int(np.floor(x[v]))
            lower_hi = hi.copy()
            lower_hi[v] = mid
            upper_lo = lo.copy()
            upper_lo[v] = mid + 1
            left = visit(lo, lower_hi)
            right = visit(upper_lo, hi)
            nodes.append([v, mid, left, right])
            return len(nodes) - 1
        else:
            raise RuntimeError(lp.message)
        cov = mul @ weights
        lhs = int(mul @ costs + np.maximum(scale - cov, 0) @ hi)
        rhs = int(scale * goal + np.maximum(cov - scale, 0) @ lo)
        if lhs >= rhs:
            raise RuntimeError(("rounding failure", lhs, rhs))
        leaves.append([scale, [[int(i), int(mul[i])] for i in np.flatnonzero(mul)]])
        return -len(leaves)

    lo = np.zeros(n, dtype=np.int64)
    hi = np.full(n, goal, dtype=np.int64)
    hi[root] = 0
    start = visit(lo, hi)
    used = sorted({i for _, terms in leaves for i, _ in terms})
    remap = {i: j for j, i in enumerate(used)}
    for _, terms in leaves:
        for term in terms:
            term[0] = remap[term[0]]
    data = {
        "traces": traces,
        "root": root,
        "goal": goal,
        "weights": weights[used].tolist(),
        "nodes": nodes,
        "leaves": leaves,
        "start": start,
    }
    Path(output).write_text(json.dumps(data, separators=(",", ":")) + "\n")
    print("tree", len(nodes), len(leaves), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("bank")
    p.add_argument("output")
    p.add_argument("--root", type=int, default=54)
    p.add_argument("--goal", type=int, default=64)
    p.add_argument("--limit", type=int, default=20000)
    p.add_argument("--moves", action="store_true")
    p.add_argument("--strong", action="store_true")
    a = p.parse_args()
    from hunt_graphs import product_graph, EDGES

    branch(
        np.load(a.bank),
        a.root,
        a.goal,
        a.limit,
        a.output,
        product_graph(EDGES[0], EDGES[0]) if a.moves else None,
        a.strong,
    )
