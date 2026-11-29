"""Finite forcing-tree experiment. Labels are numbered by first occurrence per part."""
from argparse import ArgumentParser
from itertools import combinations
from math import comb
from collections import Counter
from functools import reduce
from operator import or_


def patterns(rows, k):
    sizes = [max(col) + 2 for col in zip(*rows)]
    # Bit j represents the j-th row in lexicographic product order. Each
    # column's truth table consists of repeated contiguous blocks of ones.
    total = 1
    for size in sizes:
        total *= size
    universe = (1 << total)-1
    masks = {}
    stride = total
    for i,size in enumerate(sizes):
        stride //= size
        pattern = universe // ((1 << (stride*size))-1) * ((1 << stride)-1)
        for j in range(size-1):
            masks[i,j] = pattern << (stride*j)
    legal = universe
    for row in rows:
        counts = [universe] + [0]*(k+1)
        for i,j in enumerate(row):
            for n in range(k+1,0,-1):
                counts[n] |= counts[n-1] & masks[i,j]
        legal &= counts[1] & ~counts[k+1]
    # Compress to dense indices so query scoring uses small integers.
    candidates = []
    while legal:
        low = legal & -legal
        index = low.bit_length()-1
        digits = []
        for size in reversed(sizes):
            index, digit = divmod(index,size)
            digits.append(digit)
        candidates.append(tuple(reversed(digits)))
        legal ^= low
    return candidates


def children(rows, k):
    r = len(rows[0])
    candidates = patterns(rows,k)
    masks = {(i,j):0 for i,col in enumerate(zip(*rows)) for j in range(max(col)+1)}
    for n,x in enumerate(candidates):
        for v in enumerate(x):
            if v in masks:
                masks[v] |= 1 << n
    # A query that meets many possible witnesses reduces the branching factor.
    # Any query is sound. Exhaustive optimization is only used on small nodes.
    vertices = sorted(masks, key=lambda v: -masks[v].bit_count())
    best = []
    covered = 0
    for _ in range(r-1):
        v = max((v for v in vertices if v not in best),
                key=lambda v: (masks[v] & ~covered).bit_count())
        best.append(v)
        covered |= masks[v]
    if comb(len(vertices), r-1) <= 30000:
        for query in combinations(vertices, r-1):
            mask = reduce(or_, (masks[v] for v in query))
            if mask.bit_count() > covered.bit_count():
                best, covered = query, mask
                if covered.bit_count() == len(candidates):
                    break
    # An avoiding witness could repeat an old edge. Require the chosen query to
    # hit every old row before excluding repeats from the candidate list.
    def hits_all(query):
        return all(any(row[i] == j for i, j in query) for row in rows)
    if not hits_all(best):
        best = None
        covered = 0
        for query in combinations(vertices, r-1):
            if not hits_all(query):
                continue
            mask = reduce(or_, (masks[v] for v in query))
            if best is None or mask.bit_count() > covered.bit_count():
                best, covered = query, mask
        if best is None:
            raise RuntimeError(f'Counterexample candidate: {rows!r}')
    return best, [x for j, x in enumerate(candidates) if not covered >> j & 1]


def run(r, k, depth, limit):
    # Start with a pair achieving maximum overlap k, after renaming parts and labels.
    root = [(0,)*r, (0,)*k + (1,)*(r-k)]
    counts = Counter()
    unresolved = None
    def visit(rows):
        nonlocal unresolved
        if counts['expanded'] >= limit or len(rows) >= depth:
            counts['unexpanded'] += 1
            if unresolved is None:
                unresolved = rows
            return
        counts['expanded'] += 1
        query, following = children(rows, k)
        if len(rows) == 2:
            print('root query', query, 'root branches', len(following))
        if not following:
            counts['closed'] += 1
        for row in following:
            visit(rows + [row])
    visit(root)
    print('rank', r, 'overlap', k, dict(counts), 'first unexpanded', unresolved)


if __name__ == '__main__':
    p = ArgumentParser()
    for key in ('rank', 'overlap', 'depth', 'nodes'):
        p.add_argument(key, type=int)
    a = p.parse_args()
    run(a.rank, a.overlap, a.depth, a.nodes)
