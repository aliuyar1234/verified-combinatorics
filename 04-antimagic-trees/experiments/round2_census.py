"""Enumerate free trees with four unary sites and test the three-site cycle.

The cycle fixes all other residues, including the root. In even order drop
the largest edge from its block, test the same cycle modulo n-1, then try
both label reflections. A fallback search only certifies an individual tree.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
import json
import random

from tree_census import edge, orient, tree_orders, verify


@lru_cache(None)
def subsets(q, size, residue):
    return tuple(sum(1 << x for x in xs)
                 for xs in combinations(range(1, q), size) if sum(xs) % q == residue)


def fill(q, children, fixed):
    pool = (1 << q) - 2
    for x in fixed.values():
        if x < q:
            pool ^= 1 << x
    jobs = []
    for block in children:
        rest = [w for w in block if w not in fixed]
        residue = -sum(fixed.get(w, 0) for w in block) % q
        if rest:
            choices = [s for s in subsets(q, len(rest), residue) if s & pool == s]
            if not choices:
                return
            jobs.append((choices, rest))
        elif residue:
            return
    jobs.sort(key=lambda job: len(job[0]))

    def go(i, mask):
        if i == len(jobs):
            return {} if mask == 0 else None
        choices, rest = jobs[i]
        for s in choices:
            if s & mask == s:
                ans = go(i+1, mask ^ s)
                if ans is not None:
                    ans.update(zip(rest, (x for x in range(1, q) if s >> x & 1)))
                    return ans
    return go(0, pool)


def cycle(g, sites):
    n = len(g)
    odd = n % 2
    q = n if odd else n-1
    if odd:
        roots = sorted(sites, key=lambda r: -sum(v in sites for v in g[r]))
    else:
        roots = sorted((v for v in range(n) if len(g[v]) >= 3), key=lambda v: len(g[v]))
    for r in roots:
        parent, ch = orient(g, r)
        for cut in ([r] if odd else sites):
            if not odd and (ch[cut][0] in sites or len(g[r]) == len(g[ch[cut][0]])+1):
                continue
            active = [v for v in sites if v != cut]
            # Rotations change only the choice of first vertex. Multiplication
            # by a unit modulo q preserves feasibility, so normalize A by gcd.
            for a, b, c in (active, [active[0], active[2], active[1]]):
                regular = [block for v, block in enumerate(ch) if v not in active]
                for A in range(1, q):
                    if q % A:
                        continue
                    for B, C in permutations((x for x in range(1, q) if x != A), 2):
                        entries = [(a,A),(b,B),(c,C),(ch[a][0],(B-A)%q),
                                   (ch[b][0],(C-B)%q),(ch[c][0],(A-C)%q)]
                        if not odd:
                            entries.append((ch[cut][0],q))
                        fixed = dict(entries)
                        if any(fixed[v] != x for v,x in entries) or len(set(fixed.values())) != len(fixed):
                            continue
                        rest = fill(q, regular, fixed)
                        if rest is None:
                            continue
                        labels = {edge(parent[v],v): x for v,x in (rest | fixed).items()}
                        if odd:
                            verify(g, labels, n)
                            return True
                        for lab in (labels,{e:q if x==q else q-x for e,x in labels.items()}):
                            if len({sum(lab[edge(v,w)] for w in ns) for v,ns in enumerate(g)}) == n:
                                verify(g, lab)
                                return True
    return False


def proved_family(g, sites):
    """Match the hypotheses of the Lean constructions, trying every root."""
    n = len(g)
    centers = [v for v, ns in enumerate(g) if all(w in ns for w in sites)]
    if n % 2 and centers:
        return True
    if n % 2 == 0 and any(len(g[v]) >= 5 and len(g[v]) != 6 and
                           any(len(g[w]) == 1 for w in g[v]) for v in centers):
        return True
    for r in range(n):
        parent, ch = orient(g, r)
        if n % 2:
            active = [w for w in sites if w != r]
            counts = Counter(parent[w] for w in active)
            if r in sites:
                if len(counts) == 1 and len(ch[parent[active[0]]]) == 4:
                    return True
            elif len(ch[r]) >= 2:
                if all(k % 2 == 0 and len(ch[p])-k != 1 for p,k in counts.items()):
                    return True
                if all(len(block) % 2 == 0 for v,block in enumerate(ch) if v not in sites):
                    for a in sites:
                        chain = [a]
                        while len(chain) < 4 and ch[chain[-1]][0] in sites:
                            chain.append(ch[chain[-1]][0])
                        if len(chain) == 4:
                            return True
        elif r in sites:
            for c in sites:
                if c == r:
                    continue
                a,b = (w for w in sites if w not in (r,c))
                z, = ch[c]
                if z in (a,b) or b in g[a] or len(g[z]) == 1:
                    continue
                p = parent[a]
                if n != 12 or p != parent[b] or p != r:
                    return True
    return False


def witness(g, rng):
    n = len(g)
    es = [edge(v,w) for v,ns in enumerate(g) for w in ns if v<w]
    labels = list(range(1,n))
    for _ in range(500):
        rng.shuffle(labels)
        sums = [0]*n
        for (v,w),x in zip(es, labels):
            sums[v] += x
            sums[w] += x
        def score():
            return len({x%n for x in sums}) if n%2 else len(set(sums))
        for _ in range(n*n):
            s = score()
            if s == n:
                verify(g, dict(zip(es,labels)), n if n%2 else None)
                return
            i,j = rng.sample(range(n-1),2)
            d = labels[j]-labels[i]
            for v in es[i]: sums[v] += d
            for v in es[j]: sums[v] -= d
            if score() >= s or rng.random() < 0.025:
                labels[i], labels[j] = labels[j], labels[i]
            else:
                for v in es[i]: sums[v] -= d
                for v in es[j]: sums[v] += d
    raise RuntimeError(g)


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument('--cycle-through', type=int, default=17)
    args = parser.parse_args()
    rng = random.Random(42)
    for n, trees in tree_orders(17):
        methods = Counter()
        shapes = Counter()
        first_miss = None
        proved = 0
        for g in trees:
            sites = [v for v,ns in enumerate(g) if len(ns)==2]
            if len(sites) != 4:
                continue
            proved += proved_family(g, sites)
            shapes[sum(w in sites for v in sites for w in g[v])//2] += 1
            if n <= args.cycle_through and cycle(g, sites):
                methods['cycle'] += 1
            else:
                witness(g, rng)
                methods['witness'] += 1
                if first_miss is None and n <= args.cycle_through:
                    first_miss = g
        print(json.dumps(dict(order=n, verified=sum(methods.values()), methods=methods,
                              lean_family=proved, induced_edges=shapes, first_cycle_miss=first_miss)), flush=True)
