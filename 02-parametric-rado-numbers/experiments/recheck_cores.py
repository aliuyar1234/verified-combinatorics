"""Independent edge construction and Glucose replay on retained vertex sets."""
import json
import sys
from pathlib import Path
from pysat.solvers import Glucose42

def check(d):
    a,b=d["a"],d["b"]
    vs=d["core"]
    idx={v:i for i,v in enumerate(vs)}
    coeff=b if d["kind"]=="abb" else a
    assert all(1<=v<=d["n"] for v in vs)
    def lit(v,c): return 3*idx[v]+c+1
    edges=0
    with Glucose42() as sat:
        for x in vs: sat.add_clause([lit(x,c) for c in range(3)])
        for ix,x in enumerate(vs):
            for y in vs[ix if coeff==a else 0:]:
                numerator=a*x+coeff*y
                z,r=divmod(numerator,b)
                if r==0 and z in idx:
                    for c in range(3): sat.add_clause(list({-lit(v,c) for v in (x,y,z)}))
                    edges+=1
        assert sat.solve() is False
    return dict(kind=d['kind'],a=a,b=b,n=d['n'],vertices=len(vs),edges=edges,replayed="UNSAT")

for file in sys.argv[1:]:
    for d in map(json.loads,Path(file).read_text().splitlines()):
        if d.get("sat") is False: print(json.dumps(check(d)),flush=True)
