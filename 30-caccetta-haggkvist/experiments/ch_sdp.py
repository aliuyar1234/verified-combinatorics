"""Triangle-free flag relaxations. Codes use ternary digits for unordered pairs."""
import argparse
import itertools as it
from functools import cache
from math import factorial

import cvxpy as cp
import numpy as np
from scipy import sparse


@cache
def pairs(n):
    return list(it.combinations(range(n), 2))


def decode(code, n):
    a = np.zeros((n, n), np.int8)
    for i, j in pairs(n):
        code, d = divmod(code, 3)
        a[i, j], a[j, i] = d, (3-d) % 3
    return a


def codes(a, vertices):
    """Encode all ordered samples given by the rows of vertices."""
    return sum((3**k * a[vertices[:, i], vertices[:, j]].astype(np.int32)
                for k, (i, j) in enumerate(pairs(vertices.shape[1]))),
               start=np.zeros(len(vertices), np.int32))


@cache
def perms(n):
    return np.array(list(it.permutations(range(n))), dtype=int)


@cache
def graphs(n):
    if n == 1:
        return [0]
    seen = np.zeros(3**len(pairs(n)), bool)
    representatives = []
    for old in graphs(n-1):
        a = decode(0, n)
        a[:-1, :-1] = decode(old, n-1)
        for ext in it.product(range(3), repeat=n-1):
            a[:-1, -1] = ext
            a[-1, :-1] = (3-a[:-1, -1]) % 3
            code = int(codes(a, perms(n)[:1])[0])
            if seen[code]:
                continue
            if np.any((a[:-1, -1] == 2)[:, None] & (a[:-1, :-1] == 1)
                      & (a[:-1, -1] == 1)[None, :]):
                continue
            orbit = codes(a, perms(n))
            seen[orbit] = True
            representatives.append(int(orbit.min()))
    return sorted(representatives)


@cache
def rooted(n, r):
    """Orbit lookup under relabelings fixing each of the r roots."""
    lookup = np.full(3**len(pairs(n)), -1, np.int32)
    order = perms(n)
    keep = np.all(order[:, :r] == np.arange(r), axis=1)
    for g in graphs(n):
        a = decode(g, n)
        for x in np.unique(codes(a, order)):
            if lookup[x] < 0:
                orbit = codes(decode(x, n), order[keep])
                lookup[orbit] = orbit.min()
    return lookup


def flags(a, v, r):
    return rooted(v.shape[1], r)[codes(a, v)]


def table(n, mode):
    gs = graphs(n)
    v = perms(n)
    # A single probability distribution on unlabeled n-point samples.
    # Each block is an unnormalized Gram matrix at a labeled root type.
    from collections import defaultdict, Counter
    entries = defaultdict(list)
    def add(key, row, g, values):
        for x, total in Counter(zip(row.tolist(), values.tolist())).items():
            label, value = x
            if value:
                entries[key].append((label, g, total * value))

    for g, graph in enumerate(gs):
        a = decode(graph, n)
        for r in range(0, n-1):
            m = (n-r)//2
            left = flags(a, v[:, :r+m], r)
            right = flags(a, v[:, [*range(r), *range(r+m, r+2*m)]], r)
            typ = codes(a, v[:, :r])
            canon = rooted(r, 0)[typ] if r else typ
            for t in np.unique(typ[typ == canon]):
                keep = typ == t
                for (i, j), cnt in Counter(zip(left[keep], right[keep])).items():
                    entries[('psd', r, int(t))].append(((i,j), g, cnt))
        row = flags(a, v[:, :-1], 1)
        one = np.ones(len(v), int)
        add('degree-base', row, g, one)
        add('degree-arc', row, g, a[v[:, 0], v[:, -1]] == 1)
        if mode == 'induction':
            # Full type on n-1 roots serves as a nonnegative multiplier.
            # First k roots are parents. Last point tests membership in S,D.
            row = codes(a, v[:, :-1])
            for k in range(1, n):
                rel = a[v[:, :k], v[:, -1,None]]
                inside = (rel == 1).all(axis=1)
                allowed = (rel != 2).all(axis=1)
                witnessed = np.zeros(len(v), bool)
                for j in range(n-1):
                    others = [h for h in range(k) if h != j]
                    witnessed |= (a[v[:, others], v[:, j,None]] == 1).all(axis=1)
                add(('ind-base', k), row, g, witnessed & ~inside)
                add(('ind-arc', k), row, g, witnessed & allowed & ~inside)
    return gs, entries


def assemble(gs, entries, n, *, regular=False):
    x = cp.Variable(len(gs), nonneg=True)
    slack = cp.Variable()
    c = cp.Parameter(nonneg=True)
    constraints = [cp.sum(x) == 1]
    def matrix(key, indices):
        data = entries[key]
        return sparse.coo_matrix(([v/factorial(n) for _,_,v in data],
            ([indices[i] for i,_,_ in data], [g for _,g,_ in data])),
            shape=(len(indices),len(gs))).tocsr()
    linear = []
    handles = {}
    for key in list(entries):
        if key[0] == 'psd':
            labels = sorted({i for (i,_),_,_ in entries[key]})
            indices = {(i,j): a*len(labels)+b for a,i in enumerate(labels) for b,j in enumerate(labels)}
            mat = matrix(key, indices)
            block = cp.reshape(mat @ x, (len(labels),)*2, order='C')
            constraints.append(block >> 0)
            handles[key] = labels, constraints[-1]
        elif key == 'degree-base' or key[0] == 'ind-base':
            other = 'degree-arc' if key == 'degree-base' else ('ind-arc',key[1])
            labels = sorted({i for i,_,_ in entries[key]} | {i for i,_,_ in entries[other]})
            index = {i:j for j,i in enumerate(labels)}
            delta = (matrix(other,index) - c*matrix(key,index)) @ x
            linear.append(delta == 0 if regular and key == 'degree-base' else delta >= slack)
            handles[key] = labels, linear[-1]
    constraints += linear
    objective = cp.Minimize(0) if regular and not any(key[0] == 'ind-base' for key in entries) else cp.Maximize(slack)
    return cp.Problem(objective, constraints), c, handles


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('-n', type=int, default=5, choices=(4,5,6))
    parser.add_argument('--mode', choices=('pure','induction'), default='pure')
    parser.add_argument('--count', action='store_true')
    parser.add_argument('--regular', action='store_true')
    parser.add_argument('thresholds', type=float, nargs='*', default=[.3465])
    args = parser.parse_args()
    for n in range(3, args.n+1):
        print(n, 'vertices:', len(graphs(n)), flush=True)
    if not args.count:
        gs, entries = table(args.n,args.mode)
        problem, c, _ = assemble(gs,entries,args.n,regular=args.regular)
        for threshold in args.thresholds:
            c.value = threshold
            val = problem.solve(solver='CLARABEL', max_threads=2)
            print(args.mode, threshold, problem.status, 'max_min_slack', val, flush=True)
