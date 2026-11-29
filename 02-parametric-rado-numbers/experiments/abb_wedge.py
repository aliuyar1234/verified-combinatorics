"""CDW closure in Z[a,b], or on the slice a=kb+1. Sample bounds are a
search filter. Verifying an UNSAT core requires a separate range proof."""
import argparse
import json
from collections import defaultdict
from itertools import combinations
from pathlib import Path
from abb_lazy import solve, interval_phase

BASE=32768
B=BASE**5
def coeffs(p):
    out={}
    for j in range(5):
        for i in range(5):
            c=(p+BASE//2)%BASE-BASE//2
            assert abs(c)<BASE//4
            if c: out[i,j]=c
            p=(p-c)//BASE
    assert p==0
    return out

def run(region,steps,threshold,k):
    A=BASE if region!='ray' else k*B+1
    N=A**3+A*A+(2*B+1)*A+1
    samples=[]
    for b in [3,4,5,8,19,31,52,125,501,1979]:
        if b<threshold: continue
        near=max(b+1,int(1.618033*b)-2)
        for a in ([k*b+1] if region=='ray' else
                list(range(near,near+5))+[2*b-1,2*b,2*b+1,3*b,10*b,81*b*b]):
            if a*a+a+b<=b*b+b*a: continue
            if region=='low' and a>=2*b or region=='high' and a<2*b: continue
            samples.append((a,b))
    def good(p):
        cs=coeffs(p)
        if not cs or any(i+j>3 for i,j in cs): return False
        return all(1<=sum(c*a**i*b**j for (i,j),c in cs.items())<=a**3+a*a+(2*b+1)*a+1 for a,b in samples)
    def div(p,q):
        k,rem=divmod(p,q)
        return k if rem==0 else None
    C,D,E=B*A,B*B*A,B*(A*A+A)
    F=N-C-1
    slack=A*A+A+B-B*B-B*A
    cts={1,B,A,A+1,B*B,A*B,A*A,A*A+A,A**3,B**3,D,E,F,N,slack,2*B-A,A-2*B,B*(A*A+A+1)}
    S={x+y for x in cts for y in (0,1,-1,B,-B) if good(x+y)}
    G={q for q in (1,B,B*B,A,A+1,A*B,A*A,A*A+A,A*A+A+1,slack) if good(q) and good(B*q)}
    for step in range(steps+1):
        vs=sorted(S)
        gaps=[A*q if (q:=div(p,B)) is not None else 0 for p in vs]
        M=2**64
        def fingerprint(p):
            return sum(c*1000003**i*1000033**j for (i,j),c in coeffs(p).items())%M
        keys=[fingerprint(p) for p in vs]
        assert len(set(keys))==len(vs)
        aa,bb={'high':(89,31),'low':(83,52),'ray':(k*31+1,31)}[region]
        def phase(p):
            return interval_phase(aa,bb,sum(c*aa**i*bb**j for (i,j),c in coeffs(p).items()))
        status,indices,edges,it=solve(keys,[fingerprint(q) for q in gaps],12,[phase(p) for p in vs])
        print(json.dumps(dict(region=region,k=k,bmin=threshold,step=step,vertices=len(vs),
            iterations=it,sat=status,core=len(indices),edges=len(edges))),flush=True)
        if status is False:
            assert all(vs[z]==vs[y]+gaps[x] for x,y,z in edges)
            remap={j:i for i,j in enumerate(indices)}
            out=dict(region=region,k=k,bmin=threshold,polys=[sorted((i,j,c) for (i,j),c in coeffs(vs[v]).items()) for v in indices],
                     edges=[[remap[v] for v in e] for e in edges])
            Path(__file__).with_name(f'abb_wedge_{region}_{k}.json').write_text(json.dumps(out))
            return
        if step==steps: break
        groups=defaultdict(list)
        for p in vs:
            groups[p%A].append(p)
            q=div(p,B)
            if q and good(q) and good(A*q): G.add(q)
        for g in groups.values():
            for x,y in combinations(g,2):
                q=(y-x)//A
                for u in (q,-q):
                    if good(u) and good(B*u) and good(A*u): G.add(u)
        # Second round translates all seeds and all first-round vertices by
        # first-round gaps; retain new gaps for endpoint and seed translates.
        if step==0: seeds=set(S); small=set(G)
        cand={p+sign*A*q for p in seeds for q in G for sign in (-1,1)}
        cand.update(p+sign*A*q for p in S for q in small for sign in (-1,1))
        S.update(v for v in cand if good(v)); S.update(B*q for q in G if good(B*q))

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('region',choices=['high','low','ray']);p.add_argument('steps',type=int)
    p.add_argument('--bmin',type=int,default=3);p.add_argument('--k',type=int,default=2)
    a=p.parse_args();run(a.region,a.steps,a.bmin,a.k)
