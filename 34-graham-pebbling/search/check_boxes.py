"""Replay an integer box proof without an LP or MILP solver."""

from check_cover import check_weight
from hunt_graphs import EDGES, product_graph


def check(data):
    r = data["root"]
    goal = data["goal"]
    adj = product_graph(EDGES[0], EDGES[0])
    rows = data["weights"]
    for w in rows:
        check_weight(r, w)
    seen = set()

    def visit(index, lo, hi):
        assert index not in seen
        seen.add(index)
        if index < 0:
            scale, terms = data["leaves"][-1 - index]
            assert scale > 0
            w = [0] * 64
            for i, k in terms:
                assert k > 0 and 0 <= i < len(rows)
                for j, x in enumerate(rows[i]):
                    w[j] += k * x
            left = sum(w) + sum(max(scale - x, 0) * h for x, h in zip(w, hi))
            right = scale * goal + sum(
                max(x - scale, 0) * lower_endpoint for x, lower_endpoint in zip(w, lo)
            )
            assert left < right
            return
        if data["nodes"][index][0] == "solve":
            trace = data["traces"][data["nodes"][index][1]]
            c = lo.copy()
            for u, v, k in trace:
                assert k > 0 and v in adj[u] and c[u] >= 2 * k
                c[u] -= 2 * k
                c[v] += k
            assert c[r] > 0
            return
        v, cut, a, b = data["nodes"][index]
        assert 0 <= v < 64 and lo[v] <= cut < hi[v]
        lower_endpoint = lo.copy()
        h = hi.copy()
        lower_endpoint[v] = cut + 1
        h[v] = cut
        visit(a, lo, h)
        visit(b, lower_endpoint, hi)

    hi = [goal] * 64
    hi[r] = 0
    visit(data["start"], [0] * 64, hi)
    return r, goal, len(seen)
