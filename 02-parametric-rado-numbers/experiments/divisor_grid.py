"""Use all multiples of a^2, ab or b^2 up to the endpoint."""
import json
import sys
from pysat.solvers import Cadical195
from core_search import triples

def solve(a,b):
    n=a**3*b
    vs=sorted({v for d in (a*a,a*b,b*b) for v in range(d,n+1,d)})
    idx={v:i for i,v in enumerate(vs)}
    def var(v,c): return 3*idx[v]+c+1
    with Cadical195() as s:
        for v in vs: s.add_clause([var(v,c) for c in range(3)])
        for x,y,z in triples('aab',a,b,vs):
            for c in range(3): s.add_clause(list({-var(v,c) for v in (x,y,z)}))
        s.add_clause([var(vs[0],0)])
        sat=s.solve()
    return dict(a=a,b=b,n=n,vertices=len(vs),sat=sat)

for pair in sys.argv[1:]:
    print(json.dumps(solve(*map(int,pair.split(',')))),flush=True)
