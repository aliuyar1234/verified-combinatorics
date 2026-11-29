"""Search C1.1 on the slice a=2b+1. Vertices are cubics in a divided by D.
For the indicated residue a mod lcm(2,D), the vertices are integers.
At a large evaluation point the equation test is an exact identity test.
"""
from itertools import product
import json
import sys
from pysat.solvers import Cadical195

def solve(k,d,res):
    a=512*k*d+res
    b=(a-1)//2
    n=a**3+2*a*a+1
    vs=sorted({s//d for c3 in range(d+1) for c2,c1,c0 in product(range(-k,k+1),repeat=3)
               if (s:=((c3*a+c2)*a+c1)*a+c0)%d==0 and 1<=s//d<=n})
    idx={v:i for i,v in enumerate(vs)}
    count=0
    with Cadical195() as solver:
        for i in idx.values(): solver.add_clause([3*i+1,3*i+2,3*i+3])
        for x in vs:
            if x%b: continue
            delta=a*(x//b)
            if delta>n: continue
            i=idx[x]
            for j,y in enumerate(vs):
                if y+delta>n: break
                z=idx.get(y+delta)
                if z is None: continue
                for c in range(1,4): solver.add_clause([-3*i-c,-3*j-c,-3*z-c])
                count+=1
        solver.conf_budget(50000)
        status=solver.solve_limited()
    return dict(k=k,denominator=d,residue=res,vertices=len(vs),edges=count,sat=status,n_present=n in idx)

for trio in sys.argv[1:]:
    print(json.dumps(solve(*map(int,trio.split(',')))),flush=True)
