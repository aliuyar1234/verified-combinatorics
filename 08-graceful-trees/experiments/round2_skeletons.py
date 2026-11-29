"""Extract path lengths and original vertices from numbered trees with at most five leaves."""
from collections import Counter
from itertools import pairwise

from pendant_census import check
from round2_formulas import spider_labels
from tree_census import code, neighbors


def skeleton(adj):
    """Return the branch degrees and the degree-two chains, each with both endpoints."""
    if not adj or sum(len(row) == 1 for row in adj) > 5:
        raise ValueError('expected a nonempty tree with at most five leaves')
    chains = []
    for start, row in enumerate(adj):
        if len(row) == 2:
            continue
        for v in row:
            path = [start, v]
            while len(adj[v]) == 2:
                left, right = adj[v]
                v = right if left == path[-2] else left
                path.append(v)
            if start < v:
                chains.append(tuple(path))
    degrees = tuple(sorted(len(row) for row in adj if len(row) > 2))
    assert degrees in [(), (3,), (4,), (5,), (3,3), (3,4), (3,3,3)]
    # Recover every original edge exactly once, preserving its vertex IDs.
    original = sorted((v,w) for v,row in enumerate(adj) for w in row if v < w)
    recovered = sorted(tuple(sorted(e)) for path in chains for e in pairwise(path))
    assert original == recovered
    return degrees, chains


def label_numbered_spider(adj, degrees, chains):
    if len(degrees) > 1:
        raise ValueError('expected a spider')
    if len(adj) == 1:
        return {0: 0}
    hub = (next(i for i, row in enumerate(adj) if len(row) > 2)
           if degrees else chains[0][0])
    arms = [p if p[0] == hub else p[::-1] for p in chains]
    assert all(p[0] == hub for p in arms)
    labels = spider_labels(tuple(len(p)-1 for p in arms))
    order = [hub] + [v for p in arms for v in p[1:]]
    return dict(zip(order, labels, strict=True))


def main():
    trees = {code([[]]): []}
    counts = Counter()
    for n in range(1,17):
        next_trees = {}
        for edges in trees.values():
            adj = neighbors(n,edges)
            if sum(len(row) == 1 for row in adj) <= 5:
                degrees, chains = skeleton(adj)
                counts['skeletons'] += 1
                if len(degrees) <= 1:
                    f = label_numbered_spider(adj,degrees,chains)
                    check(f,edges,n)
                    counts['spider labelings'] += 1
            if n < 16:
                for v in range(n):
                    adj[v].append(n)
                    adj.append([v])
                    key = code(adj)
                    if key not in next_trees:
                        next_trees[key] = edges+[(v,n)]
                    adj.pop()
                    adj[v].pop()
        trees = next_trees
    print('Through order 16:', dict(counts))


if __name__ == '__main__':
    main()
