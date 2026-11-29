"""Shrink remaining cores with conflict budgets. Unknown trials keep the vertex."""
import argparse
import json
import random
from pysat.solvers import Cadical195
from core_search import bound, sparse, triples

def find(kind,a,b,budget):
    n=bound(kind,a,b)
    if kind=='abb':
        candidates=[sparse(kind,a,b,n)]
    else:
        d=b//2 if b%2==0 else b
        candidates=[sorted({v for s in (a,d) for v in range(s,n+1,s)}),
                    list(range(1,n+1))]
    for vs in candidates:
        idx={v:i for i,v in enumerate(vs)}
        ids={v:3*len(vs)+i+1 for i,v in enumerate(vs)}
        rev={i:v for v,i in ids.items()}
        var=lambda x,c:3*idx[x]+c+1
        with Cadical195() as s:
            for v,i in ids.items(): s.add_clause([-i,*[var(v,c) for c in range(3)]])
            for x,y,z in triples(kind,a,b,vs):
                vertices=tuple(dict.fromkeys((x,y,z)))
                for c in range(3): s.add_clause([-var(v,c) for v in vertices])
            s.conf_budget(500000)
            status=s.solve_limited(assumptions=list(ids.values()))
            if status is not False: continue
            keep=s.get_core()
            order=keep.copy()
            random.Random(71).shuffle(order)
            uncertain=set()
            for i in order:
                if i not in keep: continue
                s.conf_budget(budget)
                status=s.solve_limited(assumptions=[j for j in keep if j!=i])
                if status is False: keep=s.get_core()
                if status is None: uncertain.add(i)
            # UNSAT is invariant after each deletion. A previous SAT witness
            # survives subsequent removals, so only UNKNOWN trials are open.
            return dict(kind=kind,a=a,b=b,n=n,core=sorted(rev[i] for i in keep),
                        inclusion_minimal=not bool(uncertain & set(keep)),
                        undecided_deletions=len(uncertain & set(keep)),sat=False)
    return dict(kind=kind,a=a,b=b,n=n,result="No obstruction in completed searches")

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('kind')
    p.add_argument('pairs',nargs='+')
    p.add_argument('--budget',type=int,default=250)
    args=p.parse_args()
    for pair in args.pairs:
        a,b=map(int,pair.split(','))
        print(json.dumps(find(args.kind,a,b,args.budget)),flush=True)
