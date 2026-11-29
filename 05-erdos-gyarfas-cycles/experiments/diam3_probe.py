"""Named graph checks and budgeted SAT probes. UNKNOWN gives no order bound."""
import argparse
from collections import deque
from itertools import combinations


def cycle_edges(adj, length, limit):
    found = []
    def path(p, used):
        if len(found) >= limit:
            return
        if len(p) == length:
            if p[0] in adj[p[-1]] and p[1] < p[-1]:
                found.append(p[:])
            return
        for w in sorted(adj[p[-1]]):
            if w > p[0] and w not in used:
                path(p+[w], used|{w})
    for u in range(len(adj)):
        path([u], {u})
    return found


def distances(adj, u):
    d = [len(adj)]*len(adj)
    d[u] = 0
    q = deque([u])
    while q:
        v = q.popleft()
        for w in adj[v]:
            if d[w] == len(adj):
                d[w] = d[v]+1
                q.append(w)
    return d


def graph(n, edges):
    adj = [set() for _ in range(n)]
    for a,b in edges:
        adj[a].add(b)
        adj[b].add(a)
    return adj


def named():
    examples = {}
    for m in range(3,19):
        for j in range(1,(m+1)//2):
            edges = [(i,(i+1)%m) for i in range(m)] + [(i,m+i) for i in range(m)]
            edges += [(m+i,m+(i+j)%m) for i in range(m)]
            examples[f"GP({m},{j})"] = graph(2*m,edges)
    examples["Heawood"] = graph(14, [(i,7+(i+d)%7) for i in range(7) for d in (0,1,3)])
    # Five pentagons, five pentagrams, and the affine incidence edges over F5.
    edges = [(5*a+i,5*a+(i+1)%5) for a in range(5) for i in range(5)]
    edges += [(25+5*b+j,25+5*b+(j+2)%5) for b in range(5) for j in range(5)]
    edges += [(5*a+i,25+5*b+(i+a*b)%5) for a in range(5) for b in range(5) for i in range(5)]
    examples["Hoffman–Singleton"] = graph(50,edges)
    for name,adj in examples.items():
        diam = max(max(distances(adj,u)) for u in range(len(adj)))
        if diam <= 3:
            witness = cycle_edges(adj,4,1) or cycle_edges(adj,8,1)
            print(name, "diameter", diam, "cycle", witness)


def probe(n, rounds, conflicts):
    from pysat.card import CardEnc, EncType
    from pysat.formula import IDPool
    from pysat.solvers import Glucose4
    pool = IDPool()
    def edge(i,j):
        return pool.id(tuple(sorted((i,j))))
    with Glucose4() as solver:
        for u in range(n):
            solver.append_formula(CardEnc.atleast([edge(u,v) for v in range(n) if u!=v],
                bound=3, vpool=pool, encoding=EncType.seqcounter).clauses)
        for i in (1,2,3):
            solver.add_clause([edge(0,i)])
        def block(p):
            solver.add_clause([-edge(a,b) for a,b in zip(p,p[1:]+p[:1])])
        for a,b,c,d in combinations(range(n),4):
            for p in ([a,b,c,d],[a,b,d,c],[a,c,b,d]):
                block(p)
        pairs = list(combinations(range(n),2))
        for r in range(rounds):
            solver.conf_budget(conflicts)
            sat = solver.solve_limited()
            if sat is not True:
                return ("UNSAT" if sat is False else "UNKNOWN conflict budget"),r
            model = set(solver.get_model())
            adj = graph(n,[(u,v) for u,v in pairs if edge(u,v) in model])
            cycles = cycle_edges(adj,8,64)
            for p in cycles:
                block(p)
            far = [(u,v) for u in range(n) for v,d in enumerate(distances(adj,u)) if u<v and d>3]
            for u,v in far:
                # Any new path must enlarge an endpoint neighborhood or add an
                # edge between their existing neighborhoods.
                needed = {edge(t,x) for t in (u,v) for x in range(n) if x!=t and x not in adj[t]}
                needed |= {edge(x,y) for x in adj[u] for y in adj[v]}
                solver.add_clause(sorted(needed))
            if not cycles and not far:
                return ("WITNESS",[(u,v) for u,v in pairs if v in adj[u]]),r+1
        return "UNKNOWN round budget",rounds


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--sat", nargs=2, type=int, metavar=("FIRST","LAST"))
    p.add_argument("--rounds", type=int, default=8)
    p.add_argument("--conflicts", type=int, default=500)
    args=p.parse_args()
    if args.sat:
        for n in range(args.sat[0],args.sat[1]+1):
            print(n,probe(n,args.rounds,args.conflicts),flush=True)
    else:
        named()
