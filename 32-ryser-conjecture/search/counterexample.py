"""Bounded exact SAT search over partitions of the edge indices in each part."""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import combinations
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver


def find_cover(blocks, n, budget):
    @lru_cache(None)
    def search(left, t):
        if not left:
            return ()
        if not t:
            return None
        pivot = left & -left
        options = sorted((b for b in blocks if b & pivot),
                         key=lambda b: -(b & left).bit_count())
        for b in options:
            result = search(left & ~b, t-1)
            if result is not None:
                return (b,) + result
        return None
    return search((1 << n)-1, budget)


def run(r, nu, n, iterations, conflicts, private_pairs=False):
    t = (r-1)*nu
    ids = IDPool()

    def same(i, a, b):
        return ids.id((i, min(a,b), max(a,b)))

    with Solver(name='glucose4') as sat:
        # The projection onto two parts has cover number > t. By the
        # bipartite matching theorem it contains t+1 disjoint projected pairs.
        # Relabel their corresponding rows first.
        if n<=t:
            print('no candidate: at most t rows')
            return
        for i in (r-2,r-1):
            for a,b in combinations(range(t+1),2):
                sat.add_clause([-same(i,a,b)])
        for i in range(r):
            for a,b,c in combinations(range(n), 3):
                x,y,z = same(i,a,b),same(i,a,c),same(i,b,c)
                for pos,other,third in ((x,y,z),(y,x,z),(z,x,y)):
                    sat.add_clause([pos,-other,-third])
            reps=[]
            for a in range(n):
                rep=ids.id(('first',i,a))
                reps.append(rep)
                before=[same(i,a,b) for b in range(a)]
                for eq in before:
                    sat.add_clause([-rep,-eq])
                sat.add_clause([rep]+before)
            sat.append_formula(CardEnc.atleast(reps,t+1,vpool=ids))
            # Outside one block, pair intersecting rows until at most nu remain.
            max_others = n+nu-2*t-1
            for a in range(n):
                neighbors = [same(i,a,b) for b in range(n) if a != b]
                if max_others < 0:
                    sat.add_clause([])
                elif max_others < len(neighbors):
                    sat.append_formula(CardEnc.atmost(neighbors,max_others,vpool=ids))
        if nu == 1:
            for a,b in combinations(range(n), 2):
                equal = [same(i,a,b) for i in range(r)]
                for i in range(r):
                    sat.add_clause([equal[i]] + [-x for j,x in enumerate(equal) if j != i])
        if private_pairs and nu==1:
            # Every row needs a different private witness in each part. Each
            # auxiliary means its pair agrees exactly in the designated part.
            for i in range(r):
                by_row=[[] for _ in range(n)]
                for a,b in combinations(range(n),2):
                    private=ids.id(('private',i,a,b))
                    by_row[a].append(private)
                    by_row[b].append(private)
                    sat.add_clause([-private,same(i,a,b)])
                    for j in range(r):
                        if j!=i: sat.add_clause([-private,-same(j,a,b)])
                for witnesses in by_row:
                    sat.add_clause(witnesses)
        for group in combinations(range(n), nu+1):
            sat.add_clause([same(i,a,b) for a,b in combinations(group,2) for i in range(r)])
        for it in range(iterations):
            sat.conf_budget(conflicts)
            status = sat.solve_limited()
            if status is not True:
                print('UNSAT' if status is False else 'conflict limit', 'cover cuts',it)
                return
            positive = set(x for x in sat.get_model() if x > 0)
            blocks = {}
            rows = [[] for _ in range(n)]
            for i in range(r):
                for a in range(n):
                    block = sum(1 << b for b in range(n)
                                if b == a or same(i,a,b) in positive)
                    blocks[block] = i
                    rows[a].append((block & -block).bit_length()-1)
            cover = find_cover(blocks, n, t)
            if cover is None:
                print('counterexample candidate', rows)
                return
            # For this particular choice of part/representative pairs, some row
            # must miss them all. New variables express candidate avoiding rows.
            anchors = [(blocks[b], (b & -b).bit_length()-1) for b in cover]
            choices = []
            for a in range(n):
                if any(a == b for i,b in anchors):
                    continue
                avoid = ids.id(('avoid', it, a))
                choices.append(avoid)
                for i,b in anchors:
                    sat.add_clause([-avoid,-same(i,a,b)])
            sat.add_clause(choices)
        print('iteration limit', 'cover cuts', iterations)


if __name__ == '__main__':
    p = ArgumentParser()
    for key in ('rank','matching','edges','iterations','conflicts'):
        p.add_argument(key, type=int)
    p.add_argument('--private-pairs',action='store_true')
    a = p.parse_args()
    run(a.rank,a.matching,a.edges,a.iterations,a.conflicts,a.private_pairs)
