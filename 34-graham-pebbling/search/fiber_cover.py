import argparse
import json
from pathlib import Path
from fiber_check import check
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix
from fibers import factor_adj, demands
from hunt_graphs import EDGES, distances


def shortest_paths(adj, d, u, y):
    if u == y:
        yield [u]
    else:
        for v in adj[u]:
            if d[v, y] + 1 == d[u, y]:
                for rest in shortest_paths(adj, d, v, y):
                    yield [u, *rest]


class Problem:
    def __init__(
        self,
        r,
        bank,
        paths=False,
        symmetry=False,
        propagate=False,
        pool=False,
        rooted=False,
    ):
        self.r = r
        self.base = np.load(bank).astype(float)
        self.sym = np.array([], dtype=int).reshape(0, 64)
        if symmetry:
            from fiber_symmetry import inequalities

            self.sym = np.array(inequalities(r))
        self.base_cost = self.base.sum(1)
        adj = factor_adj(EDGES[0])
        d = np.array([distances(adj, i) for i in range(8)])
        self.cap = np.array(
            [2 ** (d[r // 8][u // 8] + d[r % 8][u % 8]) - 1 for u in range(64)]
        )
        features = []
        hi = []
        self.rules = []
        self.index = {}
        self.labels = []
        donors = [s for s in range(64) if self.cap[s] >= 15]
        for trans in (0, 1):
            rr = r % 8 if trans else r // 8
            cc = r // 8 if trans else r % 8
            target = 8 * demands(adj, rr)
            for s in donors:
                src = s % 8 if trans else s // 8
                ids = []
                for i in range(8):
                    f = np.zeros(64, dtype=int)
                    for j in range(8):
                        v = j * 8 + i if trans else i * 8 + j
                        if v != s:
                            f[v] = 8 if j == cc else 1
                    key = tuple(f)
                    if key not in self.index:
                        self.labels.append([trans, i, s])
                        self.index[key] = len(hi)
                        hi.append(8 * 2 ** d[rr, i] - 1)
                        features.append(f)
                    ids.append(self.index[key])
                ws = 2 ** d[src]
                self.rules.append(
                    (s, np.array(ids), target, ws, target @ ws - 1, (trans, 8, None, 0))
                )
                if rooted and max(d[cc]) == 2:
                    exact_ids = []
                    for i in range(8):
                        f = np.zeros(64, dtype=int)
                        for j in range(8):
                            v = j * 8 + i if trans else 8 * i + j
                            if v != s:
                                f[v] = 4 if j == cc else 1
                        key = tuple(f)
                        if key not in self.index:
                            self.labels.append([7 + trans, i, s])
                            self.index[key] = len(hi)
                            hi.append(4 * (1 << d[rr, i]) + 3)
                            features.append(f)
                        exact_ids.append(self.index[key])
                    quotas = (target // 8) * 4 + (target > 0) * 4
                    self.rules.append(
                        (
                            s,
                            np.array(exact_ids),
                            quotas,
                            ws,
                            quotas @ ws - 1,
                            (trans, 4, "exact", 4),
                        )
                    )
                if rooted and self.cap[s] == max(self.cap):
                    cc_source = s // 8 if trans else s % 8
                    scale = 1 << int(d[cc_source, cc])
                    local = scale >> d[:, cc]
                    offset = int(local.sum()) - 2 * scale + 1
                    weighted_ids = []
                    for i in range(8):
                        f = np.zeros(64, dtype=int)
                        for j in range(8):
                            v = j * 8 + i if trans else 8 * i + j
                            if v != s:
                                f[v] = local[j]
                        key = tuple(f)
                        if key not in self.index:
                            self.labels.append([5 + trans, i, s])
                            self.index[key] = len(hi)
                            hi.append(scale * (1 << d[rr, i]) + offset - 1)
                            features.append(f)
                        weighted_ids.append(self.index[key])
                    quotas = (target // 8) * scale + (target > 0) * offset
                    self.rules.append(
                        (
                            s,
                            np.array(weighted_ids),
                            quotas,
                            ws,
                            quotas @ ws - 1,
                            (trans, scale, "rooted", offset),
                        )
                    )
                if paths and self.cap[s] == max(self.cap):
                    start = s // 8 if trans else s % 8
                    scale = 2 ** d[start, cc]
                    for path in shortest_paths(adj, d, start, cc):
                        path_ids = []
                        for i in range(8):
                            f = np.zeros(64, dtype=int)
                            for depth, j in enumerate(path):
                                v = j * 8 + i if trans else i * 8 + j
                                if v != s:
                                    f[v] = 1 << depth
                            key = tuple(f)
                            if key not in self.index:
                                self.labels.append([3 + trans, i, s, path])
                                self.index[key] = len(hi)
                                hi.append(scale * 2 ** d[rr, i] - 1)
                                features.append(f)
                            path_ids.append(self.index[key])
                        quotas = (target // 8) * scale
                        self.rules.append(
                            (
                                s,
                                np.array(path_ids),
                                quotas,
                                ws,
                                quotas @ ws - 1,
                                (trans, scale, path, 0),
                            )
                        )
        self.unit = []
        for v in range(64):
            self.unit.append(len(hi))
            self.labels.append([2, v, -1])
            f = np.zeros(64, dtype=int)
            f[v] = 1
            features.append(f)
            hi.append(self.cap[v])
        self.features = np.array(features)
        self.high = np.array(hi)
        from fiber_intervals import Intervals

        self.interval = (
            Intervals(self.features, self.unit, self.sym) if propagate else None
        )
        self.pool = pool
        self.guess = np.zeros(64)
        self.payment = 2 ** (
            d[np.arange(64)[:, None] // 8, np.arange(64)[None, :] // 8]
            + d[np.arange(64)[:, None] % 8, np.arange(64)[None, :] % 8]
        )
        self.meetings = None
        self.strong = False
        self.trace_cuts = False
        self.packets = {}
        self.last_active = None
        self.nodes = 0
        self.pricer = None
        self.known = {tuple(w) for w in self.base}

    def solve(self, L, H):
        fs = self.features
        mats = [self.base, self.sym, fs, -fs]
        rhs = [self.base_cost, np.zeros(len(self.sym)), H, -L]
        for s, ids, target, ws, base, trans in self.rules:
            lower_endpoint = L[ids]
            h = H[ids]
            left = np.minimum(lower_endpoint, target)
            alpha = (np.minimum(h, target) - left) / np.maximum(1, h - lower_endpoint)
            beta = left - alpha * lower_endpoint
            row = (alpha * ws) @ fs[ids]
            row[:, s] += 1
            mats.append(row)
            rhs.append(base - beta @ ws)
        raw = np.vstack(mats)
        bounds = np.concatenate(rhs)
        # Reclaim unused rows from the same virtual source plan. Every pile in
        # those rows is disjoint from every fiber whose quota is positive.
        pooled = {}
        if self.pool:
            offset = len(self.base) + len(self.sym) + 2 * len(fs)
            for s, ids, target, ws, base, meta in self.rules:
                if meta[0] == "meet":
                    offset += len(target)
                    continue
                direction = meta[0]
                coord = np.arange(64) % 8 if direction else np.arange(64) // 8
                prices = self.payment[s]
                for v in np.flatnonzero(
                    (self.guess > prices - 1 + 1e-6) & (np.arange(64) != s)
                ):
                    selected = np.flatnonzero(target[:, coord[v]] == 0) + offset
                    cost = int(prices[v])
                    raw[selected, v] += 1 / cost
                    bounds[selected] += (cost - 1) / cost
                    for j in selected:
                        pooled.setdefault(int(j), []).append(int(v))
                offset += len(target)
        rows = self.last_active
        if rows is None or self.last_shape != len(raw):
            rows = np.arange(len(raw))
        while True:
            A = csc_matrix(raw[rows])
            lp = linprog(
                -np.ones(64),
                A_ub=A,
                b_ub=bounds[rows],
                bounds=list(zip(np.zeros(64), self.cap)),
                method="highs",
            )
            if lp.status == 2:
                from scipy.sparse import hstack

                soft = hstack([A, csc_matrix(-np.ones((A.shape[0], 1)))])
                lp = linprog(
                    np.r_[-np.ones(64), 1000000],
                    A_ub=soft,
                    b_ub=bounds[rows],
                    bounds=list(zip(np.zeros(64), self.cap)) + [(0, None)],
                    method="highs",
                )
            if not lp.success or -lp.fun < self.goal - 1e-6 or len(rows) == len(raw):
                break
            gap = raw @ lp.x - bounds
            violated = np.flatnonzero(gap > 1e-6)
            if not len(violated):
                break
            add = violated[np.argsort(-gap[violated])[:75]]
            more = np.union1d(rows, add)
            if len(more) == len(rows):
                break
            rows = more
        if lp.success:
            active = rows[np.abs(lp.ineqlin.marginals) > 1e-12]
            # Retain the current basis and all explicit feature bounds.
            start = len(self.base)
            self.last_active = np.union1d(
                active, np.arange(start, start + len(self.sym) + 2 * len(fs))
            )
            self.last_shape = len(raw)
        if not lp.success:
            raise RuntimeError(lp.message)
        if -lp.fun < self.goal - 1e-6:
            scale = 10**10
            mult = np.maximum(0, np.rint(-lp.ineqlin.marginals * scale))
            terms = []
            for j0 in np.flatnonzero(mult):
                j = int(rows[j0])
                original = j
                if j < len(self.base):
                    tag = ["w", j]
                elif j < len(self.base) + len(self.sym):
                    tag = ["sym", j - len(self.base)]
                else:
                    j -= len(self.base) + len(self.sym)
                    if j < 2 * len(fs):
                        tag = ["hi" if j < len(fs) else "lo", j % len(fs)]
                    else:
                        j -= 2 * len(fs)
                        for s, ids, target, ws, base, trans in self.rules:
                            if j < len(target):
                                break
                            j -= len(target)
                        if trans[0] == "meet":
                            terms.append([int(mult[j0]), trans[1][j]])
                            continue
                        direction, denom, path, offset = trans
                        b = ((target[j] - (target[j] > 0) * offset) // denom).tolist()
                        tag = (
                            ["f", direction, s, b]
                            if path is None
                            else ["r", direction, s, b]
                            if path == "rooted"
                            else ["exact", direction, s, b]
                            if path == "exact"
                            else ["p", direction, s, b, path]
                        )
                if original in pooled:
                    tag = ["pool", pooled[original], tag]
                terms.append([int(mult[j0]), tag])
            return -lp.fun, None, [scale, terms]
        if self.meetings and self.meetings.extend(
            self, lp.x, L[self.unit], H[self.unit]
        ):
            return self.solve(L, H)
        if self.pricer and len(self.base) < self.row_limit:
            fresh = []
            for w in self.pricer.price(lp.x):
                tag = tuple(w)
                if tag not in self.known:
                    self.known.add(tag)
                    fresh.append(w)
            if fresh:
                old_size = len(self.base)
                self.base = np.vstack([self.base, np.array(fresh)])
                self.base_cost = self.base.sum(axis=1)
                # New weights precede the symmetry, feature and fiber rows.
                # Move their cached indices and keep the active relaxation.
                active = self.last_active
                if active is not None:
                    added = len(fresh)
                    self.last_active = np.union1d(
                        np.where(active < old_size, active, active + added),
                        np.arange(old_size, old_size + added),
                    )
                    self.last_shape += added
                return self.solve(L, H)
        self.guess = lp.x.copy()
        e = fs @ lp.x
        best = -1
        split = None
        for s, ids, target, ws, base, trans in self.rules:
            diff = (np.minimum(e[ids], target) @ ws) + lp.x[s] - base
            j = diff.argmax()
            if diff[j] <= best:
                continue
            t = target[j]
            lower_endpoint = L[ids]
            h = H[ids]
            left = np.minimum(lower_endpoint, t)
            alpha = (np.minimum(h, t) - left) / np.maximum(1, h - lower_endpoint)
            loss = (
                np.minimum(e[ids], t) - left - alpha * (e[ids] - lower_endpoint)
            ) * ws
            k = loss.argmax()
            if loss[k] > 1e-7 and lower_endpoint[k] < t[k] < h[k]:
                best = diff[j]
                split = (ids[k], t[k])
        if self.strong and -lp.fun < self.goal + 1:
            # A small relaxation suffices to rank candidate splits. Child leaves
            # still need the full, independently checked integer certificate.
            from scipy.sparse import vstack

            focus = self.last_active
            basis = csc_matrix(raw[focus])
            values = fs @ lp.x
            cuts = np.floor(values + 1e-8).astype(int)
            frac = np.minimum(values - cuts, 1 - values + cuts)
            valid = (L <= cuts) & (cuts < H) & (frac > 1e-5)
            priority = np.flatnonzero(valid)
            priority = priority[np.argsort(-frac[priority])[:8]]
            best_score = (3, float("inf"))
            for f in priority:
                scores = []
                for sign, bound in ((1, cuts[f]), (-1, -cuts[f] - 1)):
                    probe = linprog(
                        -np.ones(64),
                        A_ub=vstack((basis, csc_matrix(sign * fs[f]))),
                        b_ub=np.r_[bounds[focus], bound],
                        bounds=list(zip(np.zeros(64), self.cap)),
                        method="highs",
                    )
                    scores.append(-probe.fun if probe.success else -np.inf)
                score = (sum(q >= self.goal - 1e-6 for q in scores), max(scores))
                if score < best_score:
                    best_score, split = score, (f, cuts[f])
                if score[0] == 0:
                    break
        return -lp.fun, split, lp.x

    def visit(self, L, H, goal, limit):
        self.nodes += 1
        if self.nodes > limit:
            raise RuntimeError("limit")
        if self.interval:
            L, H = L.copy(), H.copy()
            if not self.interval.tighten(L, H):
                return ["empty"]
        ub, split, x = self.solve(L, H)
        if self.nodes < 5 or self.nodes % 250 == 0:
            print("node", self.nodes, ub, split, flush=True)
        if ub < goal - 1e-6:
            return x
        if self.trace_cuts:
            from trace import route_trace
            from hunt_graphs import product_graph

            if not hasattr(self, "product"):
                self.product = product_graph(EDGES[0], EDGES[0])
                self.distances = distances(self.product, self.r)
            stock = np.floor(x + 1e-7).astype(int)
            witness = route_trace(
                self.product, stock.tolist(), self.r, self.distances, self.nodes
            )
            if witness:
                need, trace = witness
                sites = tuple((v, k) for v, k in enumerate(need) if k)
                self.packets[sites] = trace
            best = None
            for sites, trace in self.packets.items():
                missing = [(v, k) for v, k in sites if L[self.unit[v]] < k]
                if not missing:
                    return ["solve", trace]
                if len(missing) <= 3 and all(stock[v] >= k for v, k in missing):
                    rank = len(missing), -max(k for _, k in missing)
                    if best is None or rank < best[0]:
                        best = rank, max(missing, key=lambda u: u[1])
            if best:
                v, k = best[1]
                split = self.unit[v], k - 1
        if split is None:
            frac = np.abs(x - np.rint(x))
            if max(frac) > 1e-6:
                v = int(np.argmax(frac))
                split = (self.unit[v], int(np.floor(x[v])))
            else:
                from trace import exact_trace, route_trace
                from hunt_graphs import product_graph

                adj = product_graph(EDGES[0], EDGES[0])
                stock = np.rint(x).astype(int).tolist()
                witness = route_trace(
                    adj, stock, self.r, distances(adj, self.r), self.nodes
                )
                if witness is None:
                    witness = exact_trace(adj, stock, self.r)
                if witness is None:
                    raise RuntimeError(("unresolved integer placement", stock))
                need, trace = witness
                v = next((v for v in range(64) if L[self.unit[v]] < need[v]), None)
                if v is None:
                    return ["solve", trace]
                split = (self.unit[v], need[v] - 1)
        v, m = split
        h = H.copy()
        h[v] = m
        lower_endpoint = L.copy()
        lower_endpoint[v] = m + 1
        return [
            "split",
            int(v),
            int(m),
            self.visit(L, h, goal, limit),
            self.visit(lower_endpoint, H, goal, limit),
        ]


def build(
    root,
    goal,
    bank,
    dest,
    limit,
    pricing=False,
    detours=False,
    paths=False,
    symmetry=False,
    propagate=False,
    pool=False,
    rooted=False,
    strong=False,
    trace_cuts=False,
    large=False,
    meet=False,
):
    p = Problem(root, bank, paths, symmetry, propagate, pool, rooted)
    p.goal = goal
    p.strong = strong
    p.trace_cuts = trace_cuts
    if meet:
        from meeting import Meetings

        p.meetings = Meetings(root, p.payment, p.cap)
    if pricing or large:
        from price import Pricer

        p.pricer = Pricer(root, detours=detours, large=large)
        p.row_limit = len(p.base) + 4000
    tree = p.visit(np.zeros(len(p.high), dtype=int), p.high, goal, limit)
    used = {}

    def prune(node):
        if node[0] in ("solve", "empty"):
            return
        if node[0] == "split":
            prune(node[3])
            prune(node[4])
            return
        for _, tag in node[1]:
            if tag[0] == "w":
                index = tag[1]
                tag[1] = used.setdefault(index, len(used))

    prune(tree)
    data = {
        "root": root,
        "goal": goal,
        "tree": tree,
        "features": p.labels,
        "symmetry": symmetry,
        "propagate": propagate,
        "weights": p.base[list(used)].astype(int).tolist(),
    }
    print("exact check", check(data), flush=True)
    Path(dest).write_text(json.dumps(data, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("root", type=int)
    p.add_argument("goal", type=int)
    p.add_argument("bank")
    p.add_argument("output")
    p.add_argument("--limit", type=int, default=3000)
    p.add_argument("--price", action="store_true")
    p.add_argument(
        "--detours",
        action="store_true",
        help="Include non-shortest tree extensions in pricing",
    )
    p.add_argument(
        "--paths", action="store_true", help="Use weighted paths in donor fibers"
    )
    p.add_argument(
        "--symmetry", action="store_true", help="Order interchangeable fibers"
    )
    p.add_argument("--propagate", action="store_true")
    p.add_argument(
        "--pool", action="store_true", help="Pool unused piles at the virtual source"
    )
    p.add_argument(
        "--rooted",
        action="store_true",
        help="Use weighted row potentials with their rounding deficit",
    )
    p.add_argument(
        "--strong",
        action="store_true",
        help="Probe integer feature splits near the target mass",
    )
    p.add_argument(
        "--trace-cuts",
        action="store_true",
        help="Reuse legal packets from fractional LP solutions",
    )
    p.add_argument(
        "--large",
        action="store_true",
        help="Price C5 and complete bipartite product cores",
    )
    p.add_argument(
        "--meet",
        action="store_true",
        help="Combine product-site payments at a shared vertex",
    )
    a = p.parse_args()
    build(
        a.root,
        a.goal,
        a.bank,
        a.output,
        a.limit,
        a.price or a.detours,
        a.detours,
        a.paths,
        a.symmetry,
        a.propagate,
        a.pool,
        a.rooted,
        a.strong,
        a.trace_cuts,
        a.large,
        a.meet,
    )
