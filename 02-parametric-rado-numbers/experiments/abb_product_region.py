"""Search a genuine two-dimensional region a=bt+r for r=1 or -1.
Bounds are proved by comparing coefficients after shifting b,t to an orthant.
Vertex templates are lifted from the denominators and columns in fixed-b cores.
"""
from pathlib import Path
from itertools import product
import argparse
import json
from pysat.solvers import Cadical195

RAD=1073741824
def cs(v):
    ans=[]
    for _ in range(25):
        c=(v+RAD//2)%RAD-RAD//2
        assert abs(c)<RAD//4
        ans.append(c)
        v=(v-c)//RAD
    assert not v
    return ans

def templates(r,bmin,tmin,w):
    b=RAD**5+bmin
    t=RAD+tmin
    a=b*t+r
    n=a**3+a*a+(2*b+1)*a+1
    cap=cs(n)
    def good(v):
        if not 1<=v<=n: return False
        co=cs(v)
        return co[0]>0 and all(0<=x<=y for x,y in zip(co,cap))
    # c_i are small combinations of 1,b,b²,b³. Root columns for upper
    # vertices are 0,1,b and the corresponding negative or squared residues.
    D=range(-w,w+1)
    c0s={i*b+j*b*b+k*b**3+v for i in D for j in (-1,0,1) for k in (0,1) for v in (-1,0,1)}
    c1s={i+j*b+k*b*b for i in D for j in D for k in (-1,0,1)}
    c2s={i+j*b for i in D for j in (0,1)}
    anchors={}
    for c0,c1,c2 in product(c0s,c1s,c2s):
        x=(c2*a+c1)*a+c0
        q,rem=divmod(x,b)
        if rem==0 and good(x) and good(q*a): anchors[x]=q*a
    vs=set(anchors)
    cols={0,1,b,-1,-b,b*b}
    for c in cols:
        if good(c): vs.add(c)
        vs.update(v for g in anchors.values() if good(v:=g+c))
    return a, b, vs, anchors

def run(r,bmin,tmin,w):
    a,b,vs,anchors=templates(r,bmin,tmin,w)
    vs=sorted(vs);idx={v:i for i,v in enumerate(vs)}
    groups={}
    for v in vs: groups.setdefault(v%a,[]).append(v)
    edges=[]
    with Cadical195() as s:
        for i in range(len(vs)): s.add_clause([4*i+1,4*i+2,4*i+3])
        for col in groups.values():
            for j,y in enumerate(col):
                for k in range(j+1,len(col)):
                    z=col[k]
                    x=b*((z-y)//a)
                    if x not in anchors: continue
                    e=(idx[x],idx[y],idx[z])
                    edges.append(e)
                    for c in (1,2,3): s.add_clause([-4*i-c for i in e])
        s.conf_budget(500000)
        status=s.solve_limited()
        if status:
            m=set(s.get_model());colors=[next(c for c in (1,2,3) if 4*i+c in m) for i in range(len(vs))]
            assert all(len({colors[i] for i in e})>1 for e in edges)
    print(json.dumps(dict(r=r,bmin=bmin,tmin=tmin,w=w,vertices=len(vs),edges=len(edges),sat=status)),flush=True)
    if status is False:
        Path(__file__).with_name(f'abb_product_{r}.json').write_text(json.dumps(dict(r=r,bmin=bmin,tmin=tmin,
            polys=[cs(v) for v in vs],edges=edges)))
if __name__=='__main__':
    p=argparse.ArgumentParser()
    for name in ('r','bmin','tmin','width'): p.add_argument(name,type=int)
    a=p.parse_args();run(a.r,a.bmin,a.tmin,a.width)
