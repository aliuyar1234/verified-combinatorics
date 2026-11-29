"""Force the homogeneous two-parameter bound by searching cubics in a/b."""
import json
from itertools import product
from pathlib import Path
from pysat.solvers import Cadical195
from abb_closure import encode, shift, digits, BASE

def run(k,t0):
    n=[1,7,5,1]
    cap=shift(n,t0)
    def good(cs):
        p=shift(cs,t0)
        return p[0]>0 and all(0<=x<=y for x,y in zip(p,cap))
    vs=sorted(encode(cs) for cs in product(range(-k,k+1),range(-k,k+1),range(-k,k+1),range(2)) if good(cs))
    ids={v:i for i,v in enumerate(vs)}
    with Cadical195() as solver:
        for i in range(len(vs)): solver.add_clause([-4*i-4,4*i+1,4*i+2,4*i+3])
        edges=[]
        for i,x in enumerate(vs):
            gap=BASE*x
            if gap>vs[-1]: break
            for j,y in enumerate(vs):
                if gap+y>vs[-1]: break
                z=ids.get(gap+y)
                if z is None: continue
                for c in (1,2,3): solver.add_clause([-4*i-c,-4*j-c,-4*z-c])
                edges.append((i,j,z))
        sat=solver.solve(assumptions=[4*i+4 for i in range(len(vs))])
        print(json.dumps(dict(k=k,t0=t0,vertices=len(vs),edges=len(edges),sat=sat)),flush=True)
        if sat: return False
        core=sorted((g-4)//4 for g in solver.get_core())
    ids={j:i for i,j in enumerate(core)}
    path=Path(__file__).with_name('abb_homogeneous_graph.json')
    path.write_text(json.dumps(dict(b=1,d=1,r=0,t0=t0,endpoint=n,vertices=[digits(vs[i]) for i in core],
        edges=[[ids[i] for i in e] for e in edges if all(i in ids for i in e)])))
    return True
if __name__=='__main__':
    for t0 in (1,2,3,4):
        for k in (5,7):
            if run(k,t0): raise SystemExit
