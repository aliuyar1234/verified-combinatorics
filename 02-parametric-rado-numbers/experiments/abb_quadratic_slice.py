"""Symbolic search at a=b²+r for r in {-1,1}. Differences by a preserve
the residue column, while every anchor is a multiple of the indeterminate b."""
from itertools import product
from math import comb
from pathlib import Path
import json
import sys
from abb_lazy import interval_phase,solve

BASE=1<<24
def coefficients(v):
    ans=[]
    for _ in range(7):
        c=(v+BASE//2)%BASE-BASE//2
        assert abs(c)<BASE//4
        ans.append(c);v=(v-c)//BASE
    assert v==0
    return ans
def evaluate(cs,t):
    return sum(c*t**i for i,c in enumerate(cs))
def shifted(cs,t):
    return [sum(cs[j]*comb(j,i)*t**(j-i) for j in range(i,7)) for i in range(7)]
def search(r,w,t):
    b=BASE;a=b*b+r;n=a**3+a**2+(2*b+1)*a+1
    cap=shifted(coefficients(n),t)
    def fits(v):
        if not 1<=v<=n: return False
        p=shifted(coefficients(v),t)
        return p[0]>0 and all(0<=c<=lim for c,lim in zip(p,cap))
    gaps={}
    cols={0,1,-1,b,-b,b*b,-b*b}
    for cs in product(range(-w,w+1),range(-w,w+1),range(-w,w+1),range(-w,w+1),[0,1]):
        q=sum(c*b**i for i,c in enumerate(cs))
        x=b*q
        if fits(x) and fits(a*q): gaps[x]=a*q
    vs=set(gaps)
    for c in cols:
        if fits(c): vs.add(c)
        vs.update(p for g in gaps.values() if fits(p:=g+c))
    assert n in vs
    vs=sorted(vs)
    vals=[coefficients(v) for v in vs]
    m=2**64
    keys=[evaluate(p,3584963)%m for p in vals];assert len(set(keys))==len(keys)
    ds=[evaluate(coefficients(gaps.get(v,0)),3584963)%m for v in vs]
    probe=53
    result,keep,es,it=solve(keys,ds,16,[interval_phase(probe**2+r,probe,evaluate(p,probe)) for p in vals])
    print(json.dumps(dict(r=r,width=w,bmin=t,vertices=len(vs),anchors=len(gaps),sat=result,iterations=it)),flush=True)
    if result is False:
        assert all(gaps[vs[x]]+vs[y]==vs[z] for x,y,z in es)
        ids={v:i for i,v in enumerate(keep)}
        Path(__file__).with_name(f'abb_quadratic_{r}.json').write_text(json.dumps(dict(
            r=r,bmin=t,vertices=[vals[i] for i in keep],edges=[[ids[i] for i in e] for e in es])))
if __name__=='__main__': search(*map(int,sys.argv[1:]))
