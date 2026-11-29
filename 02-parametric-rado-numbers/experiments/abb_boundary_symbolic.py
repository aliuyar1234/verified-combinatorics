"""Search on a²-ab-b²+a+b=s. Work in the quotient using degree <2 in a.
For s=1 use the infinite integral orbit (a,b)->(5a+3b-1,3a+2b).
Each returned edge is an exact identity modulo the displayed relation."""
import json
import sys
from itertools import product
from pathlib import Path
from abb_lazy import solve,interval_phase

BASE=4096
B=BASE
A=BASE**5
def coeffs(p):
    ans=[]
    for j in range(10):
        c=(p+BASE//2)%BASE-BASE//2
        assert abs(c)<BASE//4
        ans.append(c);p=(p-c)//BASE
    assert not p
    return ans
def times_a(x,s):
    # x = h(b)+a*g(b); reduce a²=(b-1)a+b²-b+s.
    cs=coeffs(x);h=sum(c*B**i for i,c in enumerate(cs[:5]));g=sum(c*B**i for i,c in enumerate(cs[5:]))
    return (B*B-B+s)*g + A*(h+(B-1)*g)
def search(w,s=1):
    seed={1:(49,31),4:(83,52)}[s]
    orbit=[seed]
    for _ in range(4):
        a,b=orbit[-1];orbit.append((5*a+3*b-1,3*a+2*b))
    assert all(a*a-a*b-b*b+a+b==s for a,b in orbit)
    def values(p):
        cs=coeffs(p)
        return [sum(c*b**i for i,c in enumerate(cs[:5]))+a*sum(c*b**i for i,c in enumerate(cs[5:])) for a,b in orbit]
    ns=[a**3+a*a+(2*b+1)*a+1 for a,b in orbit]
    def good(p): return all(1<=v<=n for v,n in zip(values(p),ns))
    anchors={}
    for c0,c1,c2,c3,c4 in product(range(-w,w+1),range(-w,w+1),range(-w,w+1),range(-4,5),range(-4,5)):
        q=c0+c1*B+c2*A+c3*B**2+c4*A*B
        x=B*q;g=times_a(q,s)
        if good(x) and good(g): anchors[x]=g
    aa=times_a(A,s)
    for q in (1,B,B*B,A,A+1,B*A,aa,aa+A,aa+A+1,aa+A+B+1,aa+A+2*B+1):
        x=B*q;g=times_a(q,s)
        if good(x) and good(g): anchors[x]=g
    cols=[0,1,-1,B,-B,B*B,-B*B,A-B,2*B-A,A+1]
    vs=set(anchors)
    for c in cols:
        if good(c): vs.add(c)
        vs.update(p for g in anchors.values() if good(p:=c+g))
    vs=sorted(vs); assert times_a(aa+A+2*B+1,s)+1 in vs
    mask=2**64-1
    def key(p):
        cs=coeffs(p);return sum(c*1949317**(i%5)*5000231**(i//5) for i,c in enumerate(cs))&mask
    keys=[key(v) for v in vs];assert len(set(keys))==len(vs)
    a,b=orbit[0]
    status,ids,edges,steps=solve(keys,[key(anchors.get(v,0)) for v in vs],12,
        [interval_phase(a,b,values(v)[0]) for v in vs])
    print(json.dumps(dict(slack=s,width=w,vertices=len(vs),anchors=len(anchors),sat=status,
        iterations=steps,core=len(ids),edges=len(edges))),flush=True)
    if status is False:
        assert all(vs[y]+anchors[vs[x]]==vs[z] for x,y,z in edges)
        remap={j:i for i,j in enumerate(ids)}
        Path(__file__).with_name(f'abb_slack_{s}.json').write_text(json.dumps(dict(slack=s,
            vertices=[coeffs(vs[j]) for j in ids],edges=[[remap[j] for j in e] for e in edges])))
if __name__=='__main__': search(*map(int,sys.argv[1:]))
