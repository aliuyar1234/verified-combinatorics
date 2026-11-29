"""Price simultaneous payments from distinct product vertices to one meeting vertex."""

import numpy as np


class Meetings:
    def __init__(self, root, costs, caps):
        self.costs = costs
        self.groups = {}
        self.known = set()
        self.routes = []
        for source in np.flatnonzero(caps == max(caps)):
            full = int(costs[source, root])
            for meet in range(len(caps)):
                target = int(costs[meet, root])
                if source == meet or int(costs[source, meet]) * target != full:
                    continue
                sites, slots = [], []
                for v, cap in enumerate(caps):
                    unit = int(costs[v, meet])
                    if v == source or costs[source, v] * unit != costs[source, meet]:
                        continue
                    for k in range(1, min(target, (int(cap) + unit - 1) // unit) + 1):
                        sites.append(v)
                        slots.append(k)
                if sites:
                    v = np.array(sites)
                    unit = costs[v, meet]
                    self.routes.append(
                        (int(source), meet, full, target, v, unit, unit * slots)
                    )

    def extend(self, problem, x, low, high):
        if len(self.known) >= 1500:
            return False
        proposals = []
        for src, meet, full, quota, v, unit, threshold in self.routes:
            # The k-th slot at v pays for one more pebble at the meeting vertex.
            # Its gain falls with k, so the largest quota gains form legal prefixes.
            prev = threshold - unit
            true = np.clip(x[v] - prev, 0, unit)
            left = np.clip(low[v] - prev, 0, unit)
            right = np.clip(high[v] - prev, 0, unit)
            slope = (x[v] - low[v]) / np.maximum(1, high[v] - low[v])
            chord = left + slope * (right - left)
            for value in (chord, true):
                gains = value * self.costs[src, v]
                take = np.argsort(-gains, kind="stable")[:quota]
                take = take[gains[take] > 1e-8]
                excess = x[src] + gains[take].sum() - (full - 1)
                if excess <= 1e-6:
                    continue
                counts = np.bincount(v[take], minlength=len(x))
                sites = tuple((int(j), int(counts[j])) for j in np.flatnonzero(counts))
                key = src, meet, sites
                if key not in self.known:
                    proposals.append(
                        (excess, key, counts * self.costs[:, meet], full - 1)
                    )
        if not proposals:
            return False
        added = False
        for _, key, row, rhs in sorted(proposals, key=lambda z: -z[0])[:16]:
            if key in self.known:
                continue
            self.known.add(key)
            src, meet, sites = key
            tag = ["meet", src, meet, sites]
            group = self.groups.get(src)
            if group is None:
                group = self.groups[src] = len(problem.rules)
                problem.rules.append(
                    (
                        src,
                        np.array(problem.unit),
                        row[None, :],
                        self.costs[src],
                        np.array([rhs]),
                        ("meet", [tag]),
                    )
                )
            else:
                s, ids, target, ws, base, meta = problem.rules[group]
                meta[1].append(tag)
                problem.rules[group] = (
                    s,
                    ids,
                    np.vstack([target, row]),
                    ws,
                    np.append(base, rhs),
                    meta,
                )
            added = True
        if added:
            # Previously selected weight, symmetry and feature bounds keep their
            # indices. Recompute the indices of all varying-size transfer groups.
            if problem.last_active is not None:
                fixed = len(problem.base) + len(problem.sym) + 2 * len(problem.high)
                problem.last_active = problem.last_active[problem.last_active < fixed]
                problem.last_shape = fixed + sum(len(rule[2]) for rule in problem.rules)
        return added
