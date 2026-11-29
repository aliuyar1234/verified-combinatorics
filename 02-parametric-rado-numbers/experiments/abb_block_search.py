"""Build selected residue columns from blocks of multiples of b and b squared."""
import argparse
import json
from collections import defaultdict
from pathlib import Path
from pysat.solvers import Cadical195
from abb_closure import BASE as A, digits, shift

def run(b,r,t0,margin):
    start=b*t0+r
    n=A**3+A*A+(2*b+1)*A+1
    # Store b times each label as a polynomial in a.
    def poly(v):
        p=shift(digits(v),start)
        assert p[0]%b==0
        return [p[0]//b,p[1],p[2]*b,p[3]*b*b]
    cap=poly(b*n)
    def fits(v):
        if not 0<v<=b*n: return False
        c=poly(v)
        return c[0]>0 and all(0<=x<=y for x,y in zip(c,cap))
    anchors={}
    klist={0,1,b-1,b}
    if margin>=2: klist.update(range(b+1))
    offsets={j*b*b+u*b for j in range(-b-1,b+2) for u in (-1,0,1)} | {j*b for j in range(-2*b-3,2*b+4)} | {0,1,-1}
    for c2 in klist:
        active_offsets=offsets
        if margin==3 and c2 not in (0,b):
            if c2 in (1,b-1,b-2):
                active_offsets={c for c in offsets if c%b**2==0 or abs(c)<=2*b*b} | {1}
            else:
                active_offsets={0,1,b*b,-b*b}
        for c0 in active_offsets:
            for j in range(-b-margin,b+margin+1):
                c1=b*j+(-c2*r-c0*pow(r,-1,b))%b
                x=c2*A*A+c1*A+c0
                if fits(b*x) and 0<A*x<b*n: anchors[b*x]=A*x
    vs=set(anchors) | {b*(A+b)}
    for c in (0,1,b,b*b):
        if c and fits(b*c): vs.add(b*c)
        for gap in anchors.values():
            if c==1 and gap not in [b*A*v for v in (0,1,b)] and gap not in [b*(A**3+A*A+A*j) for j in (1,b+1,2*b+1)]: continue
            if c in (b,b*b) and margin>=2: continue
            if fits(v:=gap+b*c): vs.add(v)
    assert b*n in vs
    vs=sorted(vs)
    idx={v:i for i,v in enumerate(vs)}
    groups=defaultdict(list)
    for i,v in enumerate(vs): groups[digits(v)[0]].append((i,v))
    edges=[]
    with Cadical195() as solver:
        for i in range(len(vs)): solver.add_clause([-4*i-4,4*i+1,4*i+2,4*i+3])
        # x=y=b gives z=a+b, hence their colors differ.
        pair=[idx[b*b],idx[b*(A+b)]]
        solver.add_clause([4*pair[0]+1]);solver.add_clause([4*pair[1]+2])
        for group in groups.values():
            for l,(j,y) in enumerate(group):
                for k,z in group[l+1:]:
                    x=b*((z-y)//A)
                    if x not in anchors: continue
                    e=(idx[x],j,k)
                    for h in (1,2,3): solver.add_clause([-4*i-h for i in e])
                    edges.append(e)
        solver.conf_budget(200000)
        status=solver.solve_limited(assumptions=[4*i+4 for i in range(len(vs))])
        out=dict(b=b,r=r,start=start,margin=margin,vertices=len(vs),edges=len(edges),sat=status)
        if status is False:
            keep=sorted(set(pair)|{(v-4)//4 for v in solver.get_core()})
            remap={k:i for i,k in enumerate(keep)}
            sub=[[remap[i] for i in e] for e in edges if all(i in remap for i in e)]
            polys=[shift(poly(vs[i]),-t0) for i in keep]
            path=Path(__file__).with_name(f'abb_block_{b}_{r}.json')
            path.write_text(json.dumps(dict(b=b,d=b,r=r,t0=t0,vertices=polys,edges=sub),separators=(',',':')))
            out.update(core=len(keep),core_edges=len(sub))
        print(json.dumps(out),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    for name in ('b','r','t0','margin'): p.add_argument(name,type=int)
    args=p.parse_args()
    run(**vars(args))
