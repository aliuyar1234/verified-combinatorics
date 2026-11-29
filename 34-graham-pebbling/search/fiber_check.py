"""Independent integer/rational checker for the conditional fiber certificates."""

from fractions import Fraction
from functools import cache
import gzip
import json
from pathlib import Path

from hunt_graphs import EDGES, product_graph, distances
from check_cover import check_weight


class Geometry:
    def __init__(self, root):
        self.root = root
        self.edges = EDGES[0]
        adj = [[] for _ in range(8)]
        for u, v in self.edges:
            adj[u - 1].append(v - 1)
            adj[v - 1].append(u - 1)
        self.adj = adj
        self.d = [distances(adj, i) for i in range(8)]
        self.product = product_graph(self.edges, self.edges)
        self.caps = [(1 << d) - 1 for d in distances(self.product, root)]

    def feature(self, t, i, s, path=None):
        if t in (7, 8):
            trans = t == 8
            rr, cc = (self.root % 8, self.root // 8) if trans else divmod(self.root, 8)
            assert 0 <= s < 64 and max(self.d[cc]) == 2
            w = [0] * 64
            for j in range(8):
                v = 8 * j + i if trans else 8 * i + j
                if v != s:
                    w[v] = 4 if j == cc else 1
            return w, 4 * (1 << self.d[rr][i]) + 3
        if t in (5, 6):
            trans = t == 6
            rr, cc = divmod(self.root, 8)
            sr, sc = divmod(s, 8)
            if trans:
                rr, cc, sr, sc = cc, rr, sc, sr
            assert 0 <= s < 64
            scale = 1 << self.d[sc][cc]
            local = [scale >> self.d[v][cc] for v in range(8)]
            w = [0] * 64
            for j, value in enumerate(local):
                v = 8 * j + i if trans else 8 * i + j
                if v != s:
                    w[v] = value
            return w, scale * ((1 << self.d[rr][i]) - 1) + sum(local) - scale
        if t in (3, 4):
            trans = t == 4
            rr, cc = divmod(self.root, 8)
            sr, sc = divmod(s, 8)
            if trans:
                rr, cc, sr, sc = cc, rr, sc, sr
            assert 0 <= s < 64 and len(set(path)) == len(path)
            assert path[0] == sc and path[-1] == cc
            assert all(0 <= v < 8 for v in path)
            assert all(v in self.adj[u] for u, v in zip(path, path[1:]))
            w = [0] * 64
            for j, col in enumerate(path):
                v = 8 * col + i if trans else 8 * i + col
                if v != s:
                    w[v] = 1 << j
            return w, (1 << (len(path) - 1 + self.d[rr][i])) - 1

        if t == 2:
            w = [0] * 64
            w[i] = 1
            return w, self.caps[i]
        r = self.root
        rr = r % 8 if t else r // 8
        cc = r // 8 if t else r % 8
        w = [0] * 64
        for j in range(8):
            v = 8 * j + i if t else 8 * i + j
            if v != s:
                w[v] = 8 if j == cc else 1
        return w, 8 * (1 << self.d[rr][i]) - 1

    @cache
    def reachable(self, c, r):
        if c[r]:
            return True
        for u, k in enumerate(c):
            if k < 2:
                continue
            for v in self.adj[u]:
                nxt = list(c)
                nxt[u] -= 2
                nxt[v] += 1
                if self.reachable(tuple(nxt), r):
                    return True
        return False

    def weight(self, row):
        check_weight(self.root, row)


def _replay(data, *, leaf_limits=None, initial_box=None):
    if not __debug__:
        raise RuntimeError("Certificate replay requires Python assertions to be enabled")
    root = data["root"]
    goal = data["goal"]
    g = Geometry(root)
    features = []
    bounds = []
    lookup = {}
    units = {}
    for t, i, s, *path in data["features"]:
        assert (
            t in range(9)
            and len(path) == int(t in (3, 4))
            and 0 <= i < (64 if t == 2 else 8)
            and -1 <= s < 64
        )
        w, h = g.feature(t, i, s, *path)
        lookup.setdefault(tuple(w), len(features))
        if t == 2:
            units[i] = len(features)
        features.append(w)
        bounds.append(h)
    for w in data["weights"]:
        g.weight(w)

    def constraint(tag, L, H):
        kind, *args = tag
        if kind == "meet":
            source, meet, sites = args
            assert 0 <= source < 64 and 0 <= meet < 64

            def cost(u, v):
                return 1 << (g.d[u // 8][v // 8] + g.d[u % 8][v % 8])

            assert cost(source, meet) * cost(meet, root) == cost(source, root)
            assert sum(k for _, k in sites) <= cost(meet, root)
            assert len({v for v, _ in sites}) == len(sites)
            row = [0] * 64
            row[source] = 1
            rhs = cost(source, root) - 1
            for v, k in sites:
                assert 0 <= v < 64 and v != source and type(k) is int and k > 0
                assert cost(source, v) * cost(v, meet) == cost(source, meet)
                a, b = L[units[v]], H[units[v]]
                target = k * cost(v, meet)
                slope = Fraction(min(b, target) - min(a, target), max(1, b - a))
                intercept = min(a, target) - slope * a
                row[v] = cost(source, v) * slope
                rhs -= cost(source, v) * intercept
            return row, rhs
        if kind == "pool":
            donors, sub = args
            assert sub[0] in ("f", "p", "r", "exact")
            _, direction, source, quotas, *_ = sub
            row, rhs = constraint(sub, L, H)
            assert len(set(donors)) == len(donors)
            for v in donors:
                assert 0 <= v < 64 and v != source
                assert quotas[v % 8 if direction else v // 8] == 0
                cost = 1 << (g.d[source // 8][v // 8] + g.d[source % 8][v % 8])
                row[v] += Fraction(1, cost)
                rhs += Fraction(cost - 1, cost)
            return row, rhs
        if kind == "sym":
            from fiber_symmetry import inequalities

            assert data["symmetry"] is True
            return inequalities(root)[args[0]], 0
        if kind == "w":
            w = data["weights"][args[0]]
            return w, sum(w)
        if kind in ("lo", "hi"):
            f = args[0]
            return (
                (features[f], H[f])
                if kind == "hi"
                else ([-x for x in features[f]], -L[f])
            )
        assert kind in ("p", "f", "r", "exact")
        t, s, b, *path = args
        assert t in (0, 1) and 0 <= s < 64 and len(path) == int(kind == "p")
        rr = root % 8 if t else root // 8
        src = s % 8 if t else s // 8
        assert (
            len(b) == 8
            and all(type(x) is int and x >= 0 for x in b)
            and g.reachable(tuple(b), rr)
        )
        coeff = [0] * 64
        coeff[s] = 1
        rhs = -1
        for i, number in enumerate(b):
            if not number:
                continue
            weights, _ = g.feature(
                t + (3 if path else 5 if kind == "r" else 7 if kind == "exact" else 0),
                i,
                s,
                *path,
            )
            f = lookup[tuple(weights)]
            lower_endpoint, h = L[f], H[f]
            threshold = ((1 << (len(path[0]) - 1)) if path else 8) * number
            if kind == "exact":
                threshold = 4 * number + 4
            if kind == "r":
                cc = root // 8 if t else root % 8
                sc = s // 8 if t else s % 8
                scale = 1 << g.d[sc][cc]
                threshold = (
                    scale * (number - 1)
                    + sum(scale >> g.d[v][cc] for v in range(8))
                    - scale
                    + 1
                )
            alpha = Fraction(
                min(threshold, h) - min(threshold, lower_endpoint),
                max(h - lower_endpoint, 1),
            )
            beta = min(threshold, lower_endpoint) - alpha * lower_endpoint
            cost = 1 << g.d[src][i]
            rhs += cost * (threshold - beta)
            for v, x in enumerate(weights):
                if x:
                    coeff[v] += cost * alpha * x
        return coeff, rhs

    @cache
    def intervals():
        from fiber_intervals import Intervals
        from fiber_symmetry import inequalities

        return Intervals(
            features,
            [units[i] for i in range(64)],
            inequalities(root) if data.get("symmetry") else [],
        )

    nodes = 0

    def walk(tree, L, H, propagate):
        nonlocal nodes
        nodes += 1
        if tree[0] == "tighten":
            assert len(tree) == 2
            walk(tree[1], L, H, True)
            return
        if propagate:
            L, H = L.copy(), H.copy()
            if not intervals().tighten(L, H):
                assert tree == ["empty"]
                return
        if tree[0] == "solve":
            c = [L[units[i]] for i in range(64)]
            for u, v, k in tree[1]:
                assert k > 0 and v in g.product[u] and 2 * k <= c[u]
                c[u] -= 2 * k
                c[v] += k
            assert c[root] > 0
            return
        if tree[0] == "split":
            _, f, m, left, right = tree
            assert 0 <= f < len(L) and L[f] <= m < H[f]
            h = H.copy()
            h[f] = m
            lower_endpoint = L.copy()
            lower_endpoint[f] = m + 1
            walk(left, L, h, propagate)
            walk(right, lower_endpoint, H, propagate)
            return
        scale, terms = tree
        assert type(scale) is int and scale > 0
        summed = [0] * 64
        rhs = 0
        for k, tag in terms:
            assert type(k) is int and k > 0
            w, b = constraint(tag, L, H)
            rhs += k * b
            for v, x in enumerate(w):
                if x:
                    summed[v] += k * x
        rhs += sum(max(0, scale - x) * h for x, h in zip(summed, g.caps))
        assert rhs < scale * goal, (root, nodes, rhs, scale * goal)
        if leaf_limits is not None:
            leaf_limits[id(tree)] = 1 + rhs // scale

    lo, hi = initial_box if initial_box is not None else ([0] * len(bounds), bounds)
    assert len(lo) == len(hi) == len(bounds)
    walk(data["tree"], lo, hi, bool(data.get("propagate")))
    return root, goal, nodes


def check(data, *, leaf_limits=None):
    """Verify a rooted bound on the full configuration space."""
    return _replay(data, leaf_limits=leaf_limits)


def check_subtree(data, lo, hi):
    """Check a conditional proof on the given box. Return its node count only."""
    return _replay(data, initial_box=(lo, hi))[2]


def read_certificate(path):
    path = Path(path)
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rt") as stream:
        return json.load(stream)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(
        description="Replay fiber certificates with exact arithmetic."
    )
    parser.add_argument("files", nargs="+", type=Path)
    parser.add_argument(
        "--target", type=int, help="Count arithmetic leaves above this smaller target"
    )
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with Python assertions enabled")
    for path in args.files:
        limits = {} if args.target is not None else None
        print(*check(read_certificate(path), leaf_limits=limits), flush=True)
        if limits is not None:
            print(
                "arithmetic leaves above target",
                sum(x > args.target for x in limits.values()),
                "of",
                len(limits),
            )
