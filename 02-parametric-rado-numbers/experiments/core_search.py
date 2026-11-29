"""Find induced obstructions. A disabled vertex has no compulsory colour."""
import argparse
import json
import random
from math import gcd

from pysat.solvers import Cadical195


def bound(kind, a, b):
    return a**3 * b if kind == "aab" else a**3 + a**2 + (2*b+1)*a + 1


def triples(kind, a, b, vertices):
    s = set(vertices)
    if kind == "aab":
        for z in vertices:
            if z % a == 0:
                total = b * (z // a)
                for x in vertices:
                    if 2*x > total:
                        break
                    if total-x in s:
                        yield x, total-x, z
    else:
        for x in vertices:
            if x % b == 0:
                delta = a*(x//b)
                for y in vertices:
                    if y+delta > vertices[-1]:
                        break
                    if y+delta in s:
                        yield x, y, y+delta


def sparse(kind, a, b, n):
    if kind == "aab":
        return sorted({i*a**j for j in range(4) for i in range(1, a*b+1) if i*a**j <= n})
    # Differences preserve the residue mod a. Keep short runs in selected columns.
    centers = [0,a,a*a,a*b,b*b,a*a+a+2*b+1]
    residues = [0,1,b,b*b%a,(-b)%a,(-1)%a]
    return sorted({a*(i+d)+r for i in centers for d in range(-2*b-4,2*b+5)
                   for r in residues if 1<=a*(i+d)+r<=n} |
                  {b*i for i in range(1,min(n//b,2*a*a+4*b)+1)})


def solve(kind, a, b, full, below, minimize, seed):
    n = bound(kind, a, b)-below
    vertices = list(range(1,n+1)) if full else sparse(kind,a,b,n)
    ids = {v:i for i,v in enumerate(vertices)}
    def var(v,c):
        return 3*ids[v]+c+1
    gates = {v:3*len(vertices)+i+1 for i,v in enumerate(vertices)}
    reverse = {g:v for v,g in gates.items()}
    with Cadical195() as solver:
        for v,g in gates.items():
            solver.add_clause([-g]+[var(v,c) for c in range(3)])
        for x,y,z in triples(kind,a,b,vertices):
            for c in range(3):
                solver.add_clause(list({-var(v,c) for v in (x,y,z)}))
        active = list(gates.values())
        sat = solver.solve(assumptions=active)
        out = dict(kind=kind,a=a,b=b,n=n,full=full,vertices=len(active),sat=sat)
        if sat:
            model=set(solver.get_model())
            coloring={v:next(c for c in range(3) if var(v,c) in model) for v in vertices}
            assert all(len({coloring[x],coloring[y],coloring[z]})>1
                       for x,y,z in triples(kind,a,b,vertices))
            if full:
                out["coloring"]="".join(str(coloring[v]) for v in vertices)
            return out
        core=solver.get_core()
        if minimize:
            rng=random.Random(seed)
            rng.shuffle(core)
            for g in core.copy():
                if g in core:
                    trial=[v for v in core if v!=g]
                    if not solver.solve(assumptions=trial):
                        core=solver.get_core()
            assert not solver.solve(assumptions=core)
            assert all(solver.solve(assumptions=[v for v in core if v!=g]) for g in core)
        out.update(core=sorted(reverse[g] for g in core), inclusion_minimal=minimize)
        return out


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("kind",choices=["aab","abb"])
    p.add_argument("pairs",nargs="+")
    p.add_argument("--full",action="store_true")
    p.add_argument("--below",action="store_true")
    p.add_argument("--minimize",action="store_true")
    p.add_argument("--seed",type=int,default=2026)
    args=p.parse_args()
    for pair in args.pairs:
        a,b=map(int,pair.split(","))
        assert gcd(a,b)==1
        result=solve(args.kind,a,b,args.full,int(args.below),args.minimize,args.seed)
        print(json.dumps(result), flush=True)
