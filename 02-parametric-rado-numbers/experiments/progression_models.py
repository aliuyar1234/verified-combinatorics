"""Can an extremal coloring already use all colors on the top progressions?"""
import json
import sys
from pysat.solvers import Cadical195
from core_search import triples

def check(a,b):
    n=a**3*b-1
    vs=list(range(1,n+1))
    var=lambda v,c: 3*(v-1)+c+1
    top=sorted({a*a*b*i for i in range(1,a)} | {a**3*j for j in range(1,b)})
    with Cadical195() as solver:
        for v in vs:
            solver.add_clause([var(v,c) for c in range(3)])
            for c,d in [(0,1),(0,2),(1,2)]:
                solver.add_clause([-var(v,c),-var(v,d)])
        for x,y,z in triples('aab',a,b,vs):
            for c in range(3):
                solver.add_clause(list({-var(w,c) for w in (x,y,z)}))
        solver.add_clause([var(1,0)])
        for c in range(3):
            solver.add_clause([var(v,c) for v in top])
        solver.conf_budget(300000)
        status=solver.solve_limited()
        result=dict(a=a,b=b,n=n,sat=status)
        if status:
            model=set(solver.get_model())
            col={v:next(c for c in range(3) if var(v,c) in model) for v in vs}
            assert all(len({col[x],col[y],col[z]})>1 for x,y,z in triples('aab',a,b,vs))
            result['witnesses']=[next(v for v in top if col[v]==c) for c in range(3)]
            result['colors']=''.join(str(col[v]) for v in vs)
        return result
for s in sys.argv[1:]:
    print(json.dumps(check(*map(int,s.split(',')))),flush=True)
