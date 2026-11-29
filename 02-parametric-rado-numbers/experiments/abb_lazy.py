"""Incremental SAT using exact additively encoded vertices and prescribed gaps."""
from array import array
import ctypes as C
from pathlib import Path
from pysat.solvers import Cadical195

def interval_phase(a,b,x):
    c=b*a
    d=b*c
    e=b*(a*a+a)
    f=a*(a*a+a+b+1)
    if x>f or x<=c and x%b or x<=d and x%(b*b)==0: return 1
    return 2 if x<=e and x%b==0 else 0

def solve(vs,gaps,limit=24,phases=None):
    lib=C.CDLL(str(Path(__file__).with_name('abb_lazy_edges.dylib')))
    ptr64=C.POINTER(C.c_int64)
    ptr=C.POINTER(C.c_int)
    lib.violations.argtypes=[C.c_int,ptr64,ptr64,ptr,C.c_int,C.c_int,ptr]
    n=len(vs)
    vals=(C.c_int64*n)(*vs); delta=(C.c_int64*n)(*gaps)
    cap=limit*sum(bool(q) for q in gaps)
    out=(C.c_int*(3*cap))()
    edges=array('I')
    with Cadical195() as s:
        gates=[4*i+4 for i in range(n)]
        for g in gates: s.add_clause([-g,g-3,g-2,g-1])
        if phases is not None:
            s.set_phases([(4*i+j+1)*(1 if j==color else -1)
                          for i,color in enumerate(phases) for j in range(3)])
        for step in range(500):
            s.conf_budget(250000)
            sat=s.solve_limited(assumptions=gates)
            if sat is None: return None,[],[],step
            if not sat:
                core=sorted((g-4)//4 for g in s.get_core())
                keep=set(core)
                es=[tuple(edges[j:j+3]) for j in range(0,len(edges),3)
                    if edges[j] in keep and edges[j+1] in keep and edges[j+2] in keep]
                return False,core,es,step
            model=s.get_model()
            colors=[next(j for j in range(3) if model[4*i+j]>0) for i in range(n)]
            cs=(C.c_int*n)(*colors)
            found=lib.violations(n,vals,delta,cs,limit,step+19,out)
            if found==0: return True,[],[],step
            for j in range(found):
                e=out[3*j:3*j+3]
                edges.extend(e)
                for h in (1,2,3): s.add_clause([-4*i-h for i in e])
    return None,[],[],500
