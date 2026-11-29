"""Finite game for arbitrary sequences of outside neighborhoods at fixed clique order."""
from functools import cache
from itertools import combinations
import argparse
from pathlib import Path

import igraph


def game(k, single_cover=False, output=None):
    pairs = list(combinations(range(k), 2))
    m = len(pairs)
    full = (1 << m) - 1
    induced = [sum(1 << i for i,(a,b) in enumerate(pairs) if s>>a & s>>b & 1)
               for s in range(1 << k)]
    triangles = [induced[s] for s in range(1 << k) if s.bit_count() == 3]
    matchings = [(0, 0)]
    for i,(a,b) in enumerate(pairs):
        v = (1 << a) | (1 << b)
        matchings += [(h | 1 << i, u | v) for h,u in matchings if not u & v]
    matchings = sorted((h for h,_ in matchings if h), key=int.bit_count, reverse=True)
    index = {e: i for i,e in enumerate(pairs)}

    cut = sum(1 << i for i,(a,b) in enumerate(pairs) if a < k//2 <= b)
    classes = [int(a >= k//2) for a in range(k)]

    @cache
    def canon(h):
        es = [e for i,e in enumerate(pairs) if h >> i & 1]
        g = igraph.Graph(n=k, edges=es)
        return sum(1 << index[e] for e in g.permute_vertices(g.canonical_permutation(color=classes)).get_edgelist())

    @cache
    def pack(h):
        ts = [t for t in triangles if h & t == t]
        if not ts:
            return 0
        e = ts[0] & -ts[0]
        return max(pack(h ^ e), 1 + max(pack(h ^ t) for t in ts if t & e))

    @cache
    def cover(h):
        for t in triangles:
            if h & t == t:
                return 1 + min(cover(h ^ (1 << i)) for i in range(m) if t >> i & 1)
        return 0

    @cache
    def vc(h):
        return k - max(s.bit_count() for s,inside in enumerate(induced) if not inside & h)

    # Monotonicity: less spent on both covers and fewer available types can
    # only help. Store the non-dominated proven states for each residual graph.
    won = {}
    lost = {}

    @cache
    def options(local):
        return [(mm, vc(local ^ mm) - mm.bit_count(),
                 (mm & cut).bit_count() + vc((local ^ mm) & cut))
                for mm in matchings if mm & local == mm]

    @cache
    def types(h, cap):
        seen = set()
        result = []
        for vertices in sorted(range(1 << k), key=int.bit_count, reverse=True):
            d = vertices.bit_count()
            local = h & induced[vertices]
            if d <= cap and local and local not in seen:
                seen.add(local)
                result.append((d,local))
        return result

    def win(h, debt, fixed_cost, max_degree):
        r = m - h.bit_count()
        nu = pack(h)
        if 2*(r+nu) >= m:
            return True
        if single_cover:
            fixed_cost = 2*m+1
        if 2*(r+nu) < fixed_cost and 2*nu < debt+cover(h):
            return False
        key = (h,max_degree)
        winners = won.setdefault(key, [])
        if any(x >= debt and y >= fixed_cost for x,y in winners):
            return True
        losers = lost.setdefault(key, [])
        if any(x <= debt and y <= fixed_cost for x,y in losers):
            return False
        for d,local in types(h,max_degree):
            if not any(win(canon(h ^ mm), debt + delta, fixed_cost + charge, d)
                       for mm,delta,charge in options(local)):
                losers[:] = [(x,y) for x,y in losers if x < debt or y < fixed_cost]
                losers.append((debt,fixed_cost))
                return False
        winners[:] = [(x,y) for x,y in winners if x > debt or y > fixed_cost]
        winners.append((debt,fixed_cost))
        return True

    result = win(full,0,m-cut.bit_count(),k)
    print(k,result,'winning states',sum(map(len,won.values())),
          'losing states',sum(map(len,lost.values())),flush=True)
    if output is not None:
        if not result:
            raise ValueError(f'no winning certificate for order {k}')
        with (output / f'order-{k}.txt').open('w') as stream:
            for (h,d),states in sorted(won.items()):
                for debt,fixed in sorted(states):
                    print(h,d,debt,fixed,file=stream)
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('orders', nargs='+', type=int)
    parser.add_argument('--single-cover', action='store_true')
    parser.add_argument('--output', type=Path, help='existing directory for certificates')
    args = parser.parse_args()
    for k in args.orders:
        game(k, args.single_cover, args.output)
