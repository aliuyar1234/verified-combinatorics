"""Search finite split graphs. Preserve certified intervals when CP-SAT times out."""
import argparse
import itertools
import json
import math
import random
from pathlib import Path
from collections import Counter, defaultdict
from functools import lru_cache

import numpy as np
from ortools.sat.python import cp_model


@lru_cache
def cuts(k):
    masks = np.arange(1 << (k - 1), dtype=np.uint32)
    sizes = np.bitwise_count(masks).astype(np.int32)
    return masks, k * (k - 1) // 2 - sizes * (k - sizes)


def split_cut(k, neighborhoods):
    masks, base = cuts(k)
    costs = base.copy()
    for group, count in Counter(neighborhoods).items():
        inside = np.bitwise_count(masks & sum(1 << v for v in group)).astype(np.int32)
        costs += count * np.minimum(inside, len(group) - inside)
    return int(costs.min()), float(costs.mean())


def evaluate(k, groups, budget):
    cut, mean = split_cut(k, groups)
    # Identical degree-two vertices need only one representative for both
    # optima. Every triangle at this type uses its single common base edge.
    unique_pairs = sorted({s for s in groups if len(s) == 2})
    groups = unique_pairs + [s for s in groups if len(s) > 2]
    clique = range(k)
    m = math.comb(k, 2)
    clique_tau = m - k * k // 4
    clique_nu = k * ((k - 1) // 2) // 3 - int(k % 6 == 5)
    if not groups:
        return dict(nu=[clique_nu]*2, tau=[clique_tau]*2, cut=cut, mean=mean)
    triangles = list(itertools.combinations(clique, 3))
    for x, group in enumerate(groups, k):
        triangles.extend((u, v, x) for u, v in itertools.combinations(group, 2))
    incident = defaultdict(list)
    for i, triangle in enumerate(triangles):
        for edge in itertools.combinations(triangle, 2):
            incident[edge].append(i)

    # Build feasible packings even when presolve uses the entire search budget.
    tokens = {e: 1 << i for i, e in enumerate(incident)}
    triangle_masks = [sum(tokens[e] for e in itertools.combinations(t, 2)) for t in triangles]
    pure = triangle_masks[:math.comb(k, 3)]
    mixed = triangle_masks[math.comb(k, 3):]
    shuffle = random.Random(1981)
    greedy = clique_nu
    for _ in range(12):
        shuffle.shuffle(pure)
        shuffle.shuffle(mixed)
        used = count = 0
        for mask in itertools.chain(mixed, pure):
            if not used & mask:
                used |= mask
                count += 1
        greedy = max(greedy, count)

    def solve(model):
        solver = cp_model.CpSolver()
        solver.parameters.num_workers = 1
        if budget > 0:
            solver.parameters.max_deterministic_time = budget
        status = solver.solve(model)
        return solver, status in (cp_model.OPTIMAL, cp_model.FEASIBLE)

    pack = cp_model.CpModel()
    p = [pack.new_bool_var(f'p{i}') for i in range(len(triangles))]
    for ids in incident.values():
        pack.add_at_most_one(p[i] for i in ids)
    # Each vertex uses two incident edges per packed triangle.
    for v in range(k + len(groups)):
        degree = sum(v in edge for edge in incident)
        pack.add(sum(p[i] for i, t in enumerate(triangles) if v in t) <= degree // 2)
    pack.maximize(sum(p))
    solver, feasible = solve(pack)
    # A timeout before presolve can return a vacuous objective bound of zero.
    pack_lo = greedy
    pack_hi = m
    if feasible:
        pack_lo = max(pack_lo, round(solver.objective_value))
        pack_hi = min(m, round(solver.best_objective_bound))

    cover = cp_model.CpModel()
    c = {edge: cover.new_bool_var(f'c{edge}') for edge in incident}
    for t in triangles:
        cover.add_bool_or(c[e] for e in itertools.combinations(t, 2))
    cover.add(sum(c[e] for e in itertools.combinations(clique, 2)) >= clique_tau)
    for e in unique_pairs:
        cover.add(c[e] == 1)
    cover.minimize(sum(c.values()))
    solver, feasible = solve(cover)
    cover_lo = max(pack_lo, clique_tau)
    cover_hi = min(m, cut)
    if feasible:
        cover_lo = max(cover_lo, round(solver.best_objective_bound))
        cover_hi = min(cover_hi, round(solver.objective_value))
    assert pack_lo <= pack_hi and cover_lo <= cover_hi
    return dict(nu=[pack_lo, pack_hi], tau=[cover_lo, cover_hi],
                cut=cut, mean=mean)


def families(k, rng, trials):
    yield 'clique', []
    # Every nontrivial cut crosses the path. This many copies cancel
    # the largest possible saving in internal clique edges.
    yield 'forced_path', [(i, i + 1) for i in range(k - 1)] * (k * k // 4)
    if k in (7, 8, 9):
        yield 'fano', [tuple(sorted((i, (i+1) % 7, (i+3) % 7))) for i in range(7)]
    if k >= 9:
        yield 'affine_plane_3', [tuple(3*x+(s*x+b)%3 for x in range(3))
                                 for s in range(3) for b in range(3)] + [
                                     tuple(range(i,i+3)) for i in (0,3,6)]
    if k >= 13:
        yield 'projective_plane_3', [tuple(sorted((i+d)%13 for d in (0,1,3,9)))
                                     for i in range(13)]
    for i in range(trials):
        yield 'random', [tuple(sorted(rng.sample(range(k), rng.randint(3,min(5,k)))))
                         for _ in range(rng.randrange(1, 2*k))]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--min-k', type=int, default=4)
    ap.add_argument('--max-k', type=int, default=16)
    ap.add_argument('--trials', type=int, default=8)
    ap.add_argument('--mutations', type=int, default=8)
    ap.add_argument('--budget', type=float, default=0.1)
    ap.add_argument('--seed', type=int, default=1981)
    ap.add_argument('--instance', type=Path, help='JSON file containing k and groups')
    args = ap.parse_args()
    if args.instance:
        row = json.loads(args.instance.read_text())
        k = row['k']
        if not isinstance(k, int) or not 2 <= k <= 16:
            ap.error('instance k must be between 2 and 16')
        groups = []
        for group in row['groups']:
            if (len(set(group)) != len(group) or
                    any(type(v) is not int or not 0 <= v < k for v in group)):
                ap.error('each group must be a subset of the clique')
            groups.append(tuple(sorted(group)))
        print(json.dumps(evaluate(k, groups, args.budget)))
        return
    rng = random.Random(args.seed)
    for k in range(args.min_k, args.max_k + 1):
        best, parent = math.inf, []
        def score(name, groups):
            nonlocal best, parent
            row = evaluate(k, groups, args.budget)
            print(json.dumps(dict(k=k, name=name, groups=groups, **row)), flush=True)
            slack_ub = 2 * row['nu'][1] - row['tau'][0]
            if slack_ub < 0:
                raise SystemExit('possible counterexample, inspect last instance')
            if name in ('random', 'mutation') and slack_ub < best:
                best, parent = slack_ub, groups
        for name, groups in families(k, rng, args.trials):
            score(name, groups)
        for _ in range(args.mutations):
            groups = parent.copy()
            if groups and rng.random() < 0.5:
                groups.pop(rng.randrange(len(groups)))
            else:
                groups.append(tuple(sorted(rng.sample(range(k), rng.randint(3,min(5,k))))))
            score('mutation', groups)


if __name__ == '__main__':
    main()
