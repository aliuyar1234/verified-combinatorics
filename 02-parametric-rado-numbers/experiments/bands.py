"""SAT on residue bands of the two principal progressions."""
import argparse
import json
from pysat.solvers import Cadical195
from core_search import triples

def check(a,b,width):
    n=a**3*b
    vs=sorted({d*i for d,m in [(a,b),(b,a)] for i in range(1,n//d+1)
               if min(i%m,m-i%m)<=width} |
              {v for d in (a*a,b*b) for v in range(d,n+1,d)})
    ids={v:i for i,v in enumerate(vs)}
    def var(v,c): return 3*ids[v]+c+1
    with Cadical195() as s:
        for v in vs: s.add_clause([var(v,c) for c in range(3)])
        diag=None
        edges=0
        for x,y,z in triples('aab',a,b,vs):
            idx=[ids[v] for v in dict.fromkeys((x,y,z))]
            for c in range(1,4): s.add_clause([-3*i-c for i in idx])
            if x==y and x!=z and diag is None: diag=x,z
            edges+=1
        if diag:
            s.add_clause([var(diag[0],0)])
            s.add_clause([var(diag[1],1)])
        s.conf_budget(20000)
        sat=s.solve_limited()
    return dict(a=a,b=b,n=n,width=width,vertices=len(vs),edges=edges,sat=sat)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('pairs',nargs='+')
    args=p.parse_args()
    for trio in args.pairs:
        print(json.dumps(check(*map(int,trio.split(',')))),flush=True)
