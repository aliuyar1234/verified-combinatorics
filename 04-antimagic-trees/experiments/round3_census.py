"""Exact block-cover census for permutations moving up to one regular vertex."""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import permutations
import json

from round2_census import subsets
from tree_census import edge, orient, tree_orders, verify


@lru_cache(None)
def solve(q, root_slot, blocks, swaps_only=False):
    """A block lists its owner's moved index, moved children, and free capacity."""
    count = sum(owner >= 0 for owner, _, _ in blocks)
    # The maximum edge in an even tree is omitted from this modular system.
    for image in permutations(range(count)):
        if any(i == j for i, j in enumerate(image)):
            continue
        if swaps_only and any(image[j] != i for i, j in enumerate(image)):
            continue
        nonroot = [i for i in range(count) if i != root_slot]
        for first in range(1, q):
            if q % first:
                continue
            for tail in permutations([v for v in range(1, q) if v != first], len(nonroot)-1):
                incoming = [0]*count
                for i, v in zip(nonroot, (first, *tail)):
                    incoming[i] = v
                pool = (1 << q)-2
                for i in nonroot:
                    pool ^= 1 << incoming[i]
                jobs = []
                result = [()] * len(blocks)
                for k, (owner, pinned, free) in enumerate(blocks):
                    goal = 0 if owner < 0 else incoming[image[owner]] - incoming[owner]
                    residue = (goal - sum(incoming[i] for i in pinned)) % q
                    if free == 0 and residue:
                        break
                    if free == 1:
                        bit = 1 << residue
                        if not pool & bit:
                            break
                        pool ^= bit
                        result[k] = (residue,)
                    elif free > 1:
                        jobs.append((k, free, residue))
                else:
                    choices = [(k, [m for m in subsets(q, free, residue) if m & pool == m])
                               for k, free, residue in jobs]
                    choices.sort(key=lambda job: len(job[1]))
                    def cover(j, left):
                        if j == len(choices):
                            return left == 0
                        k, masks = choices[j]
                        for mask in masks:
                            if mask & left == mask and cover(j+1, left ^ mask):
                                result[k] = tuple(i for i in range(1, q) if mask >> i & 1)
                                return True
                        return False
                    if cover(0, pool):
                        return incoming, result


def candidate(g, root, children, parent, moved, cut=None, swaps_only=False):
    q = len(g) - (cut is not None)
    ids = {v:i for i,v in enumerate(moved)}
    blocks = []
    for v, ch in enumerate(children):
        marked = tuple(sorted(ids[w] for w in ch if w in ids))
        free = tuple(w for w in ch if w not in ids and w != cut)
        if marked or free or v in ids:
            blocks.append(((ids.get(v, -1), marked, len(free)), free))
    blocks.sort()
    answer = solve(q, ids.get(root, -1), tuple(b for b, _ in blocks), swaps_only)
    if answer is None:
        return False
    incoming, filled = answer
    values = {v: incoming[i] for v,i in ids.items() if v != root}
    for (_, slots), xs in zip(blocks, filled):
        values.update(zip(slots, xs))
    if cut is not None:
        values[cut] = q
    labels = {edge(parent[v], v): x for v,x in values.items()}
    if cut is None:
        verify(g, labels, q)
        return True
    for lab in (labels, {e: q if x==q else q-x for e,x in labels.items()}):
        sums = [sum(lab[edge(v,w)] for w in ns) for v,ns in enumerate(g)]
        if len(set(sums)) == len(g):
            verify(g, lab)
            return True
    return False


def dispatch(g, sites):
    n = len(g)
    if n == 6 and len(sites) == 4:
        leaf = next(v for v, ns in enumerate(g) if len(ns) == 1)
        path = [leaf]
        while True:
            onward = [w for w in g[path[-1]] if len(path) == 1 or w != path[-2]]
            if not onward:
                break
            path.append(onward[0])
        verify(g, dict(zip(map(edge, path, path[1:]), [1, 2, 3, 5, 4])))
        return 'path_six'
    if n%2:
        roots = sorted(sites, key=lambda r: -sum(v in sites for v in g[r]))
        setups = []
        for r in roots:
            active = [v for v in sites if v != r]
            if sum(w in active for v in active for w in g[v]) > 2:
                continue
            p,ch = orient(g,r)
            setups.append((r, active, p, ch, None))
    else:
        setups = []
        for r in range(n):
            if len(g[r]) < 2:
                continue
            p,ch = orient(g,r)
            for s in sites:
                if s == r:
                    continue
                cut, = ch[s]
                active = [v for v in sites if v not in (r,s)]
                if cut in active:
                    continue
                setups.append((r,active,p,ch,cut))
    for augment in (False, True):
        for r, active, p, ch, cut in setups:
            helpers = list(dict.fromkeys([r, *(p[v] for v in active)])) if augment else [None]
            for h in helpers:
                if h in active or (h is not None and h == cut):
                    continue
                moved = active + ([h] if h is not None else [])
                if candidate(g,r,ch,p,moved,cut):
                    return 'regular' if augment else 'unary'
    if n%2:
        for r in range(n):
            if len(g[r]) >= 3:
                p,ch = orient(g,r)
                if candidate(g,r,ch,p,sites):
                    return 'branch_root'
    return 'miss'


def round3_family(g, sites):
    """Match checked odd-order hypotheses, independently of the labels found."""
    if any(all(w in ns for w in sites) for ns in g):
        return 'common_neighbor'
    if sum(w in sites for v in sites for w in g[v]) == 6:
        return 'four_chain'
    for r in range(len(g)):
        parent, children = orient(g, r)
        widths = [len(block) for block in children]
        if r in sites:
            active_parents = {parent[v] for v in sites if v != r}
            if len(active_parents) == 1 and widths[next(iter(active_parents))] == 4:
                return 'three_siblings'
            for a, b, c in permutations([v for v in sites if v != r]):
                s = parent[c]
                if (parent[a] == r and parent[b] in (r, a) and
                        s not in (r, a, b, c) and widths[s] >= 3 and widths[s] != 4):
                    return 'root_move'
        elif widths[r] >= 2:
            parents = Counter(parent[v] for v in sites)
            if all(k % 2 == 0 and widths[p]-k != 1 for p, k in parents.items()):
                return 'sibling_pairs'
            if all(v not in sites and widths[v] >= 2*k and widths[v]-2*k != 1
                   for v, k in parents.items()):
                return 'independent_pair_slots'
            for a, b, c, d in permutations(sites):
                p = parent[a]
                if not (p == parent[c] and parent[b] == a and parent[d] == c):
                    continue
                for h, width in enumerate(widths):
                    if h == p or h in sites or width < 3 or width == 4:
                        continue
                    if len(g) >= 13 and widths[p] >= 3 and widths[p] != 4:
                        return 'paired_arms'
                    if len(g) == 11 and p == r and parent[h] == r and width == widths[r] == 3:
                        return 'paired_arms_eleven'
    return 'unmatched'


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--through', default=17, type=int)
    parser.add_argument('--parity', choices=['odd','even','both'], default='both')
    parser.add_argument('--branch-swaps', action='store_true',
                        help='test odd orders using two swaps at a branch root')
    parser.add_argument('--families', action='store_true',
                        help='count odd trees matching individual Lean hypotheses')
    args = parser.parse_args()
    if args.branch_swaps or args.families:
        args.parity = 'odd'
    for n, trees in tree_orders(args.through):
        if args.parity != 'both' and (args.parity == 'odd') != bool(n%2):
            continue
        stats = Counter()
        first = None
        for g in trees:
            sites = [v for v,ns in enumerate(g) if len(ns)==2]
            if len(sites) == 4:
                if args.families:
                    method = round3_family(g, sites)
                elif args.branch_swaps:
                    method = 'miss'
                    for r, ns in enumerate(g):
                        if len(ns) >= 3:
                            p, ch = orient(g, r)
                            if candidate(g, r, ch, p, sites, swaps_only=True):
                                method = 'two_swaps'
                                break
                else:
                    method = dispatch(g, sites)
                stats[method] += 1
                if method in ('miss', 'unmatched') and first is None:
                    first = g
        print(json.dumps(dict(order=n, counts=stats, first_miss=first)), flush=True)
