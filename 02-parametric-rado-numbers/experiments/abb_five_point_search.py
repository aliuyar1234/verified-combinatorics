"""Test the five-point progression condition together with the compulsory endpoint triple."""
from itertools import product
from pathlib import Path
import json
from abb_product_region import RAD, cs
from abb_lazy import solve, interval_phase

def run(base,step,tmin,width):
    u=RAD**5
    v=RAD
    b=base+step*u
    t=tmin+v
    a=b*t+1
    n=a**3+a*a+(2*b+1)*a+1
    cap=cs(n)
    def fits(x):
        if not 0<x<=n: return False
        p=cs(x)
        return p[0]>0 and all(0<=c<=d for c,d in zip(p,cap))
    anchors=[b*b,b*(a+b),b*(a+2*b),(a+b)**2,a*a+3*a*b+b*b]
    offsets=range(-width,width+1)
    scales={j*a+k*b+l*t+m*u+h for j in (0,1) for k,l,m,h in product(offsets,repeat=4)}
    scales=sorted(q for q in scales if fits(q) and fits(q*anchors[-1]))
    ceiling=a*(a*a+a+b+1)
    vs={1,b,b*b,ceiling+1,n}
    for q in scales:
        vs.update(q*x for x in anchors)
        vs.update(x for x in [b*q,a*q+1,a*q+b,a*q+b*b,n-a*q,ceiling+1-a*q] if fits(x))
    vs.update(x for q in scales for x in [b*(a*a+a+q),a*(a*a+a+q)+1] if fits(x))
    vs=sorted(vs)
    gap=[a*(x//b) if x%b==0 and a*(x//b)<n else 0 for x in vs]
    def ev(p,U,T): return sum(x*U**(j//5)*T**(j%5) for j,x in enumerate(p))
    vs_coeff=[cs(x) for x in vs]
    B=base+step*11
    phases=[interval_phase(B*(tmin+13)+1,B,ev(p,11,13)) for p in vs_coeff]
    keys=[ev(p,104729,151897)%(1<<64) for p in vs_coeff]
    assert len(set(keys))==len(keys)
    ds=[ev(cs(x),104729,151897)%(1<<64) for x in gap]
    status,keep,edges,its=solve(keys,ds,14,phases)
    print(json.dumps(dict(base=base,step=step,tmin=tmin,width=width,scales=len(scales),
                          vertices=len(vs),sat=status,iterations=its,core=len(keep))),flush=True)
    if status is False:
        assert all(vs[y]+gap[x]==vs[z] for x,y,z in edges)
        remap={k:i for i,k in enumerate(keep)}
        Path(__file__).with_name(f'abb_fivepoint_core_{base}_{step}.json').write_text(json.dumps(dict(
            polys=[vs_coeff[k] for k in keep],edges=[[remap[k] for k in e] for e in edges])))
def concrete(a,b):
    from core_search import triples
    from pysat.solvers import Cadical195
    n=a**3+a*a+(2*b+1)*a+1
    e=a*a+3*a*b+b*b
    f=a*(a*a+a+b+1)
    scales=range(1,n//e+1)
    points={b*b,f+1,n}
    for q in scales:
        points.update(q*x for x in [b*b,b*(a+b),b*(a+2*b),(a+b)**2,e])
    vs=sorted(points)
    ix={v:i for i,v in enumerate(vs)}
    edges=list(triples('abb',a,b,vs))
    with Cadical195() as sol:
        for i in range(len(vs)): sol.add_clause([3*i+1,3*i+2,3*i+3])
        for edge in edges:
            for c in range(1,4): sol.add_clause([-3*ix[v]-c for v in edge])
        sat=sol.solve()
        if sat:
            model=set(sol.get_model())
            colors={v:next(c for c in range(1,4) if 3*i+c in model) for v,i in ix.items()}
            assert all(len({colors[v] for v in edge})>1 for edge in edges)
    print(json.dumps(dict(a=a,b=b,scales=len(scales),vertices=len(vs),triples=len(edges),sat=sat)))
if __name__=='__main__':
    import sys
    if len(sys.argv)==3: concrete(*map(int,sys.argv[1:]))
    else: run(*map(int,sys.argv[1:]))
