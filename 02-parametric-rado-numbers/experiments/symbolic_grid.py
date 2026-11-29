"""SAT on polynomial identities in an indeterminate T.
Integer coefficient vectors are encoded by evaluation at a radix large
enough to make zero-testing each triple exact (no carries can cancel).
The bounds are lexicographic, so every vertex is in range for large T.
"""
import argparse
from itertools import product
import json
from pysat.solvers import Cadical195


def run(kind,k,regime):
    degree = 3 if kind=="abb" else 4
    radix=256*k+127
    a=radix if regime!="odd" else 2*radix+1
    b=3 if kind=="abb" else a+1
    n=a**3+a**2+(2*b+1)*a+1 if kind=="abb" else a**3*b
    max_leading=(n+radix**degree//2)//radix**degree
    digits=range(-k,k+1)
    vertices=sorted({sum(c*radix**i for i,c in enumerate(cs))+t*radix**degree
                     for cs in product(digits,repeat=degree) for t in range(max_leading+1)
                     if 1<=sum(c*radix**i for i,c in enumerate(cs))+t*radix**degree<=n})
    idx={v:i for i,v in enumerate(vertices)}
    def var(v,c):
        return 3*idx[v]+c+1
    count=0
    with Cadical195() as solver:
        for v in vertices:
            solver.add_clause([var(v,c) for c in range(3)])
        for anchor in vertices:
            # AAB: z = a*u; ABB: x = b*u. Mere numeric divisibility may
            # introduce spurious triples; the radix bound makes each full
            # equation an identity once all three participating values match.
            if kind=="abb":
                if anchor%b or a*(anchor//b)>n:
                    continue
                delta=a*(anchor//b)
                for y in vertices:
                    z=y+delta
                    if z>n: break
                    if z in idx:
                        for c in range(3):
                            solver.add_clause([-var(anchor,c),-var(y,c),-var(z,c)])
                        count+=1
            else:
                if anchor%a: continue
                total=b*(anchor//a)
                for x in vertices:
                    if 2*x>total: break
                    y=total-x
                    if y in idx:
                        for c in range(3):
                            solver.add_clause([-var(x,c),-var(y,c),-var(anchor,c)])
                        count+=1
        solver.conf_budget(150000)
        sat=solver.solve_limited()
        return dict(kind=kind,regime=regime,k=k,vertices=len(vertices),triples=count,sat=sat)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("kind",choices=["abb","aab"])
    p.add_argument("digits",nargs="+",type=int)
    p.add_argument("--regime",choices=["odd","all"],default="all")
    args=p.parse_args()
    for k in args.digits:
        print(json.dumps(run(args.kind,k,args.regime)),flush=True)
