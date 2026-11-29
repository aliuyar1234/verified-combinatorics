"""Independent enumeration by leaf insertion and tree-center canonical forms."""
from collections import Counter
from pendant_census import SearchLimit, check, rooted_labeling, shapes


def neighbors(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    return adj


def code(adj):
    # Every automorphism preserves the one or two centers of a tree.
    degrees = [len(row) for row in adj]
    layer = [v for v, d in enumerate(degrees) if d <= 1]
    remaining = len(adj)
    while remaining > 2:
        remaining -= len(layer)
        new = []
        for v in layer:
            for w in adj[v]:
                degrees[w] -= 1
                if degrees[w] == 1:
                    new.append(w)
        layer = new

    def rooted(v, parent):
        children = sorted(rooted(w, v) for w in adj[v] if w != parent)
        return '(' + ''.join(children) + ')'

    if len(layer) == 1:
        return rooted(layer[0], -1)
    a, b = layer
    return ''.join(sorted((rooted(a, b), rooted(b, a))))


def legs(adj):
    result = []
    for leaf, row in enumerate(adj):
        if len(row) != 1:
            continue
        leg = [leaf]
        v = row[0]
        while len(adj[v]) == 2:
            nxt = next(w for w in adj[v] if w != leg[-1])
            leg.append(v)
            v = nxt
        result.append((v, leg[::-1]))
    return sorted(result, key=lambda item: -len(item[1]))


def is_lobster(adj):
    retained = set(range(len(adj)))
    for _ in range(2):
        retained = {v for v in retained if sum(w in retained for w in adj[v]) >= 2}
    return all(sum(w in retained for w in adj[v]) <= 2 for v in retained)


def try_extensions(adj, edges, budget, solver):
    if len(adj) == 1:
        return {0: 0}
    for root, leg in legs(adj):
        removed = set(leg)
        core = [(u, v) for u, v in edges if u not in removed and v not in removed]
        try:
            f = solver(core, root, budget)
        except SearchLimit:
            continue
        if f is None:
            continue
        check(f, core, len(adj) - len(leg))
        for v in leg:
            n = len(f)
            f = {u: n - x for u, x in f.items()}
            f[v] = 0
        return f
    return None


def load_native_solver():
    import ctypes as ct
    from pathlib import Path
    lib = ct.CDLL(str(Path(__file__).with_name('root_search.bin').resolve()))
    fn = lib.solve_rooted
    ptr = ct.POINTER(ct.c_int)
    fn.argtypes = [ct.c_int, ptr, ct.c_int, ct.c_int, ptr]
    fn.restype = ct.c_int
    def solve(edges, root, budget):
        flat = [v for edge in edges for v in edge]
        buf = (ct.c_int * len(flat))(*flat)
        result = (ct.c_int * 16)()
        status = fn(len(edges), buf, root, -1 if budget is None else budget, result)
        if status == -1:
            raise SearchLimit
        if status == -2:
            raise ValueError('native solver accepts vertex indices 0 through 15')
        return {v: x for v, x in enumerate(result) if x >= 0} if status else None
    return solve


def main():
    from argparse import ArgumentParser
    parser = ArgumentParser()
    parser.add_argument('--native', action='store_true', help='use compiled root_search.bin')
    solver = load_native_solver() if parser.parse_args().native else rooted_labeling
    trees = {code([[]]): []}
    totals = Counter()
    print('order trees labelled five_leaves_or_fewer spiders lobsters degree_four_or_less_lobsters', flush=True)
    for n in range(1, 17):
        counts = Counter()
        small = set()
        next_trees = {}
        for key, edges in trees.items():
            adj = neighbors(n, edges)
            ds = list(map(len, adj))
            if ds.count(1) <= 5:
                small.add(key)
            counts['spiders'] += sum(d >= 3 for d in ds) <= 1
            lobster = is_lobster(adj)
            counts['lobsters'] += lobster
            counts['degree4'] += lobster and max(ds) <= 4
            f = try_extensions(adj, edges, 300, solver)
            if f is None:
                f = try_extensions(adj, edges, 10000, solver)
            if f is None:
                f = try_extensions(adj, edges, None, solver)
            if f is not None:
                check(f, edges, n)
                counts['labelled'] += 1
            else:
                print('no extension found', n, key, flush=True)
            if n < 16:
                for parent in range(n):
                    adj[parent].append(n)
                    adj.append([parent])
                    new = code(adj)
                    if new not in next_trees:
                        next_trees[new] = edges + [(parent, n)]
                    adj.pop()
                    adj[parent].pop()
        expected = [code(neighbors(n, edges)) for _, _, edges, _ in shapes(n)]
        assert len(small) == len(expected) and small == set(expected)
        counts['small'] = len(small)
        counts['trees'] = len(trees)
        totals.update(counts)
        print(n, *(counts[k] for k in ('trees', 'labelled', 'small', 'spiders', 'lobsters', 'degree4')), flush=True)
        trees = next_trees
    print('total', *(totals[k] for k in ('trees', 'labelled', 'small', 'spiders', 'lobsters', 'degree4')))


if __name__ == '__main__':
    main()
