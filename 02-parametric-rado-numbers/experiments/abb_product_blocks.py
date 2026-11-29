"""Test polynomial lifts of the fixed-b blocks, including separate parity lattices."""
import argparse
import json
from pathlib import Path
from abb_product_region import RAD, cs
from abb_lazy import solve, interval_phase

def run(step,base,width,repair=False,change_limit=24,rounds=80):
    u,v=RAD**5,RAD
    b=base+step*u
    t=2+v
    a=b*t+1
    n=a**3+a*a+(2*b+1)*a+1
    cap=cs(n)
    def good(x):
        if not 0<x<=n: return False
        c=cs(x)
        return c[0]>0 and all(0<=i<=j for i,j in zip(c,cap))
    short=range(-width,width+1)
    levels={j*u+i for j in range(step+1) for i in short} | {b+i for i in short}
    index=levels|{-v for v in levels}
    offsets={j*b+k for j in index for k in short}|index
    anchors={}
    for h in levels:
        for j in index:
            for l in offsets:
                for residue in (0,1):
                    q=h*a*t+j*a+l-residue*t
                    x=b*q
                    if good(x) and 0<a*q<n: anchors[x]=a*q
    anchors[b*b]=a*b
    vs=set(anchors)|{1,n-a*b,n}
    for c in [0,1,b,b*b]:
        if good(c): vs.add(c)
        vs.update(z for gap in anchors.values() if good(z:=gap+c))
    vs=sorted(vs)
    co=[cs(x) for x in vs]
    def ev(p,U,T): return sum(v*U**(i//5)*T**(i%5) for i,v in enumerate(p))
    mask=(1<<64)-1
    def key(p): return ev(p,151897,104729)&mask
    if repair:
        from abb_repair_coloring import repair as repair_graph
        U,T=107,317
        B=base+step*U
        A=B*(T+2)+1
        values=[ev(p,U,T) for p in co]
        def write_core(active,edges):
            remap={k:i for i,k in enumerate(active)}
            Path(__file__).with_name(f'abb_product_block_{step}_{base}.json').write_text(json.dumps(dict(
                step=step,base=base,polys=[co[i] for i in active],edges=[[remap[k] for k in e] for e in sorted(edges)])))
        status,it,changes,reason=repair_graph(vs,anchors,values,A,B,[interval_phase(A,B,x) for x in values],max_changes=change_limit,rounds=rounds,on_unsat=write_core)
        print(json.dumps(dict(step=step,base=base,width=width,method='repair',vertices=len(vs),
                             anchors=len(anchors),sat=status,iterations=it,changes=changes,change_limit=change_limit,round_limit=rounds,reason=reason)),flush=True)
        return
    keys=[key(c) for c in co]
    assert len(keys)==len(set(keys))
    gaps=[key(cs(anchors[x])) if x in anchors else 0 for x in vs]
    B=base+step*13
    cols=[interval_phase(B*19+1,B,ev(p,13,17)) for p in co]
    print(json.dumps(dict(stage='built',step=step,base=base,width=width,vertices=len(vs),anchors=len(anchors))),flush=True)
    status,keep,edges,it=solve(keys,gaps,8,cols)
    print(json.dumps(dict(step=step,base=base,width=width,vertices=len(vs),anchors=len(anchors),
                          sat=status,iterations=it,core=len(keep))),flush=True)
    if status is False:
        assert all(anchors[vs[x]]+vs[y]==vs[z] for x,y,z in edges)
        idx={k:i for i,k in enumerate(keep)}
        Path(__file__).with_name(f'abb_product_block_{step}_{base}.json').write_text(json.dumps(dict(
            step=step,base=base,polys=[co[k] for k in keep],edges=[[idx[k] for k in e] for e in edges])))
if __name__=='__main__':
    p=argparse.ArgumentParser()
    for name in ('step','base','width'): p.add_argument(name,type=int)
    p.add_argument('--repair',action='store_true')
    p.add_argument('--change-limit',type=int,default=24)
    p.add_argument('--rounds',type=int,default=80)
    run(**vars(p.parse_args()))
