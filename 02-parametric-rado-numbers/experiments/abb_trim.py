"""Extract a small forcing subgraph, lower its starting parameter, then emit LRAT."""
import json
import random
from pathlib import Path
from pysat.solvers import Cadical195
from abb_closure import shift
from finite_certificates import certificate

def trim(path,extra=0):
    g=json.loads(path.read_text())
    b,d,r,t0=[g[k] for k in ('b','d','r','t0')]
    vs=g['vertices']
    edges=g['edges']
    n0=r**3+r*r+(2*b+1)*r+1
    ncoeff=[n0,d*(3*r*r+2*r+2*b+1),d*d*(3*r+1),d**3]
    ncoeff=g.get("endpoint",ncoeff)
    gen=random.Random(2026)
    with Cadical195() as solver:
        for i in range(len(vs)):
            solver.add_clause([-4*i-4,4*i+1,4*i+2,4*i+3])
        for edge in edges:
            for c in range(1,4):
                solver.add_clause([-4*i-c for i in edge])
        for t in range(t0+1):
            upper=shift(ncoeff,t)
            active=[4*i+4 for i,cs in enumerate(vs) if (v:=shift(cs,t))[0]>0 and all(0<=x<=y for x,y in zip(v,upper))]
            solver.conf_budget(30000)
            if solver.solve_limited(assumptions=active) is False: break
        else:
            t=t0
            active=[4*i+4 for i in range(len(vs))]
            assert not solver.solve(assumptions=active)
        pool={(gate-4)//4 for gate in active}
        active=solver.get_core()
        # Delete batches in random order; always maintain a refuted set.
        for block in [max(4,len(active)//8),16,4,1]:
            trial_order=list(active)
            gen.shuffle(trial_order)
            for off in range(0,len(trial_order),block):
                remove=set(trial_order[off:off+block])
                if not remove.intersection(active): continue
                trial=[g for g in active if g not in remove]
                solver.conf_budget(700)
                if solver.solve_limited(assumptions=trial) is False: active=solver.get_core()
        keep={(gate-4)//4 for gate in active}
    if extra:
        # Preserve additional neighbors when a deletion-minimal graph would
        # need a much longer propagation proof.
        from collections import Counter
        for _ in range((extra+19)//20):
            counts=Counter(v for edge in edges if sum(i in keep for i in edge)>=2
                           for v in edge if v in pool and v not in keep)
            keep.update(i for i,_ in counts.most_common(20))
    radix=2**24
    vmap={}
    for i in keep:
        cs=shift(vs[i],t)
        assert all(0<=x<radix for x in cs)
        vmap[i]=sum(x*radix**j for j,x in enumerate(cs))
    kept=sorted({tuple(vmap[i] for i in edge) for edge in edges if all(i in keep for i in edge)})
    a0=d*t+r
    label=f'abb_homogeneous_{a0}' if 'endpoint' in g else f'abb_symbolic_{b}_{d}_{a0}'
    print(label,len(keep),len(kept),flush=True)
    certificate(dict(kind='abb',a=a0,b=b,n=n0,core=sorted(vmap.values())),graph=kept,label=label)

if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument('paths',nargs='+',type=Path)
    p.add_argument('--extra',type=int,default=0)
    a=p.parse_args()
    for path in a.paths: trim(path,a.extra)
