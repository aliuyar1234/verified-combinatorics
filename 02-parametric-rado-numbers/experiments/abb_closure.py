"""Iterated polynomial closure for b(z-y)=ax. For fixed b write a=dT+r.
Use exact coefficient arithmetic. A shifted nonnegative-coefficient test is
sufficient for all T >= T0. A SAT answer is independently checked on all edges.
"""
import argparse
from collections import defaultdict
from itertools import combinations
import json
from math import comb
from pathlib import Path

from pysat.solvers import Cadical195

# For fast addition and dictionary lookups encode cubics as balanced radix
# digits. Check the digits after each multiplication and each closure step.
BASE = 1 << 40


def encode(cs):
    assert len(cs) <= 4 and all(abs(c) < BASE // 8 for c in cs)
    return sum(c * BASE**i for i, c in enumerate(cs))


def digits(v):
    cs = []
    for _ in range(4):
        c = (v + BASE//2) % BASE - BASE//2
        assert abs(c) < BASE//8
        cs.append(c)
        v = (v-c)//BASE
    assert v == 0
    return cs


def shift(cs, t):
    return [sum(comb(j,i)*cs[j]*t**(j-i) for j in range(i,4)) for i in range(4)]


def run(b,d,r,t0,rounds,extra):
    A = encode([r,d])
    N = A**3+A**2+(2*b+1)*A+1
    ceiling = shift(digits(N),t0)
    def bounded(v):
        if not 1 <= v <= N: return False
        s = shift(digits(v),t0)
        return s[0] >= 1 and all(0 <= x <= y for x,y in zip(s,ceiling))
    def div_gap(g):
        c=digits(g)
        out=[]
        for i in [3,2,1]:
            q,rem=divmod(c[i],d)
            if rem: return None
            out.append(q)
            c[i-1]-=r*q
        return encode(out[::-1]) if c[0]==0 else None
    def div_b(x):
        c=digits(x)
        if any(v%b for v in c): return None
        return encode([v//b for v in c])

    C,D,E,F=b*A,b*b*A,b*(A*A+A),N-b*A-1
    centers=[0,1,b,b*b,A,A*A,A*A+A,A**3,C,D,E,F,N,b**3,b*b*(A+1),b*(A*A+A+1)]
    G={1,b,b*b,A,A+1,b*A,A*A,A*A+A,A*A+A+1}
    S={p+h for p in centers for h in (-b,-1,0,1,b) if bounded(p+h)}
    if d>1:
        # Include nearby integral quotients on this residue class.
        for p in centers:
            cs=digits(p)
            for m in (b,d):
                if all(v%m==0 for v in cs[1:]):
                    q=encode([v//m for v in cs])
                    for h in (-1,0,1):
                        if bounded(q+h): S.add(q+h)
    if extra:
        for bb, aa, points in extra:
            if bb!=b or (aa-r)%d: continue
            t=(aa-r)//d
            if t<2: continue
            for v in points:
                # Prefer a symbolic lift that preserves anchoring divisibility.
                anch = b if v%b==0 else 1
                v//=anch
                cs=[]
                for _ in range(3):
                    c=(v+t//2)%t-t//2
                    cs.append(c)
                    v=(v-c)//t
                p=anch*encode(cs+[v])
                if bounded(p): S.add(p)
    for step in range(rounds+1):
        vs=sorted(S)
        idx={v:i for i,v in enumerate(vs)}
        edges=[]
        for i,x in enumerate(vs):
            q=div_b(x)
            if q is None or A*q>=N: continue
            g=A*q
            for j,y in enumerate(vs):
                if g+y>N: break
                k=idx.get(g+y)
                if k is not None: edges.append((i,j,k))
        with Cadical195() as solver:
            for i in range(len(vs)):
                solver.add_clause([3*i+1,3*i+2,3*i+3])
            for e in edges:
                for c in range(1,4): solver.add_clause([-3*i-c for i in e])
            solver.conf_budget(200000)
            status=solver.solve_limited()
            if status:
                m=set(solver.get_model())
                colors=[next(c for c in range(1,4) if 3*i+c in m) for i in range(len(vs))]
                assert all(len({colors[i] for i in e})>1 for e in edges)
        print(json.dumps(dict(b=b,d=d,r=r,t0=t0,step=step,vertices=len(vs),edges=len(edges),sat=status)),flush=True)
        if status is False:
            out=dict(b=b,d=d,r=r,t0=t0,vertices=[digits(v) for v in vs],edges=edges)
            Path(__file__).with_name(f'abb_poly_{b}_{d}_{r}.json').write_text(json.dumps(out))
            break
        if step==rounds: break
        # Divisibility of p2-p1 by dT+r requires equal evaluations at T=-r/d.
        groups=defaultdict(list)
        for p in vs:
            cs=digits(p)
            groups[sum(c*(-r)**i*d**(3-i) for i,c in enumerate(cs))].append(p)
            q=div_b(p)
            if q is not None and bounded(q) and b*q<=N and A*q<N: G.add(q)
        for g in groups.values():
            for x,y in combinations(g,2):
                q=div_gap(y-x)
                if q is not None and bounded(q) and bounded(b*q) and A*q<N: G.add(q)
        # Known gaps admit x=bq. Distinct possible values are filtered once.
        deltas={A*q for q in G if bounded(b*q) and A*q<N}
        candidates={p+h for p in vs for g in deltas for h in (g,-g) if 1<=p+h<=N}
        S.update(v for v in candidates if bounded(v))
        S.update(b*q for q in G if bounded(b*q))


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('b',type=int)
    parser.add_argument('d',type=int)
    parser.add_argument('r',type=int)
    parser.add_argument('t0',type=int)
    parser.add_argument('rounds',type=int)
    parser.add_argument('--cores',action='store_true')
    args=parser.parse_args()
    extra=[]
    if args.cores:
        for name in ('abb_cores.jsonl','abb_boundary.jsonl','abb_49_31.jsonl','abb_83_52.jsonl'):
            for line in Path(__file__).with_name(name).read_text().splitlines():
                row=json.loads(line)
                if 'core' in row: extra.append((row['b'],row['a'],row['core']))
    run(args.b,args.d,args.r,args.t0,args.rounds,extra)
