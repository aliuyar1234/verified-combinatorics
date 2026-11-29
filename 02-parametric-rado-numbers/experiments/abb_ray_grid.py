"""Identity graphs for a=kb+1 with integral cubics in b, including b^3."""
import json
import sys
from itertools import product
from pathlib import Path
from abb_closure import encode,shift,digits,BASE
from pysat.solvers import Cadical195

def search(k,start,w,d=1,r=0):
    B=d*BASE+r;A=k*B+1;N=A**3+A*A+(2*B+1)*A+1
    cap=shift(digits(N),start)
    cols={0,1,-1,B,-B,B*B,-B*B}
    residues={x%A for x in cols}
    vs=[]
    # Enumerate p(b)/d in the b basis. For b=r+dT, integrality
    # is equivalent to p(r) being divisible by d. All b³ anchors are included.
    nb=(k*BASE+1)**3+(k*BASE+1)**2+(2*BASE+1)*(k*BASE+1)+1
    for old in product(range(-w*d,w*d+1),range(-w*d,w*d+1),range(-w,d*digits(nb)[2]+2),range(d*k**3+1)):
        c0,c1,c2,c3=shift(old,r)
        if c0%d: continue
        cs=[c0//d,c1,d*c2,d*d*c3]
        v=encode(cs)
        if v%B and v%A not in residues: continue
        vals=shift(cs,start)
        if vals[0]>=1 and all(0<=x<=y for x,y in zip(vals,cap)): vs.append(v)
    vs=sorted(set(vs));idx={v:i for i,v in enumerate(vs)}
    edges=[]
    with Cadical195() as s:
        for i in range(len(vs)): s.add_clause([-4*i-4,4*i+1,4*i+2,4*i+3])
        for i,x in enumerate(vs):
            if x%B: continue
            delta=A*(x//B)
            for j,y in enumerate(vs):
                if delta+y>N: break
                z=idx.get(delta+y)
                if z is None: continue
                e=(i,j,z);edges.append(e)
                for c in (1,2,3): s.add_clause([-4*h-c for h in e])
        forced=()
        if B in idx and B+A in idx:
            forced=(idx[B],idx[B+A])
            s.add_clause([4*forced[0]+1]);s.add_clause([4*forced[1]+2])
        s.conf_budget(250000)
        sat=s.solve_limited(assumptions=[4*i+4 for i in range(len(vs))])
        if sat:
            m=set(s.get_model());cs=[next(c for c in (1,2,3) if 4*i+c in m) for i in range(len(vs))]
            assert all(len({cs[i] for i in e})>1 for e in edges)
        if sat is False: core=sorted({(g-4)//4 for g in s.get_core()}|set(forced))
        print(json.dumps(dict(k=k,start=start,w=w,d=d,r=r,vertices=len(vs),edges=len(edges),sat=sat)),flush=True)
    if sat is False:
        ids={v:i for i,v in enumerate(core)}
        Path(__file__).with_name(f'abb_ray_{k}_{d}_{r}.json').write_text(json.dumps(dict(bdegree=d,bstart=r,d=k*d,r=k*r+1,t0=start,
            vertices=[digits(vs[v]) for v in core],edges=[[ids[v] for v in e] for e in edges if all(v in ids for v in e)])))
if __name__=='__main__': search(*map(int,sys.argv[1:]))
