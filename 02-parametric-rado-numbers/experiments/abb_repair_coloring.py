"""Repair the explicit endpoint coloring on a finite symbolic identity graph."""
from collections import defaultdict
from contextlib import nullcontext
from pysat.card import CardEnc
from pysat.solvers import Cadical195

def repair(vertices,gaps,values,a,b,baseline,max_changes=24,rounds=80,on_unsat=None):
    """All edges untouched by a repair already pass, apart from the compulsory triple."""
    ids={p:i for i,p in enumerate(vertices)}
    anchors=[(i,gaps[p]) for i,p in enumerate(vertices) if p in gaps]
    f=a*(a*a+a+b+1)
    end=f+a*b+1
    fibers=defaultdict(list)
    for i,v in enumerate(values):
        if v in (b*b,f+1,end): fibers[v].append(i)
    violations=set()
    for x in fibers[b*b]:
        if vertices[x] not in gaps: continue
        for y in fibers[f+1]:
            z=ids.get(vertices[y]+gaps[vertices[x]])
            if z is not None and values[z]==end: violations.add((x,y,z))
    if not violations: return True,0,0,'already valid'
    known=set(violations)
    pos={}
    fresh=known
    with Cadical195() as persistent:
        for iteration in range(1,rounds+1):
            active=sorted({i for e in known for i in e})
            if max_changes:
                pos={}
            added=[i for i in active if i not in pos]
            for i in added: pos[i]=3*len(pos)+1
            with (Cadical195() if max_changes else nullcontext(persistent)) as sol:
                for i in added:
                    q=pos[i]
                    sol.add_clause([q,q+1,q+2])
                    for h in range(3):
                        for j in range(h): sol.add_clause([-q-h,-q-j])
                for e in (known if max_changes else fresh):
                    for c in range(3): sol.add_clause([-pos[i]-c for i in e])
                if max_changes and len(active)>max_changes:
                    card=CardEnc.atmost([-pos[i]-baseline[i] for i in active],max_changes,top_id=3*len(active))
                    sol.append_formula(card.clauses)
                sol.set_phases([pos[i]+baseline[i] for i in active])
                sol.conf_budget(20000 if max_changes else 100000)
                bounded=sol.solve_limited()
                if bounded is False and not max_changes:
                    if on_unsat is not None: on_unsat(active,known)
                    return False,iteration,None,'forcing graph'
                if bounded is not True:
                    return None,iteration,None,('change limit infeasible' if bounded is False else 'conflict budget')
                m=set(sol.get_model())
                colors=baseline.copy()
                changes=[]
                for i in active:
                    colors[i]=next(c for c in range(3) if pos[i]+c in m)
                    if colors[i]!=baseline[i]:changes.append(i)
            found=set()
            for i in changes:
                p=vertices[i]
                c=colors[i]
                if p in gaps:
                    g=gaps[p]
                    for j,y in enumerate(vertices):
                        if colors[j]!=c: continue
                        k=ids.get(y+g)
                        if k is not None and colors[k]==c:
                            found.add((i,j,k))
                            if len(found)>=256: break
                if len(found)>=256: break
                for x,g in anchors:
                    if colors[x]!=c: continue
                    j=ids.get(p-g)
                    if j is not None and colors[j]==c: found.add((x,j,i))
                    k=ids.get(p+g)
                    if k is not None and colors[k]==c: found.add((x,i,k))
                    if len(found)>=256: break
                if len(found)>=256: break
            if not found:
                assert all(len({colors[i] for i in edge})>1 for edge in violations)
                return True,iteration,len(changes),'verified'
            assert found.isdisjoint(known)
            known.update(found)
            fresh=found
        return None,rounds,None,'round limit'
