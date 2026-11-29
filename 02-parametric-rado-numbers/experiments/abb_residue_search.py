"""Search residue classes with integer anchor polynomials and translated columns.
An anchor X admits gap aX/b when X(r) is divisible by b. Non-anchor columns
are selected from the residues frequent in the earlier concrete cores.
"""
import argparse
import json
from pathlib import Path
from pysat.solvers import Cadical195
from abb_closure import BASE as A, digits, encode, shift

def search(b,r,t0,width,columns=None,lazy=False,compact=False,focused=False,thin=False):
    a0=b*t0+r
    N=A**3+A**2+(2*b+1)*A+1
    def convert(v):
        cs=shift(digits(v),a0)
        if cs[0]%b: return None
        return [cs[0]//b,cs[1],b*cs[2],b*b*cs[3]]
    cap=convert(b*N)
    def good(v):
        if not 1<=v<=b*N: return False
        p=convert(v)
        return p is not None and p[0]>=1 and all(0<=x<=y for x,y in zip(p,cap))
    # Store b times the polynomial. Anchors have integer coefficients in a.
    anchors={}
    offsets={0,1,-1,b,-b,b*b,-b*b}
    constants={i*b for i in range(-b*b-2,b*b+3)} | offsets | set(range(-2*b,2*b+1))
    for c2 in range(0,b+1):
        for c1 in range(-width,width+1):
            for c0 in constants:
                x=encode([c0,c1,c2])
                if (c2*r*r+c1*r+c0)%b==0 and good(b*x) and A*x < b*N:
                    anchors[b*x]=A*x
    covered=columns or {0,1,b,-b,b*b,-1}
    vs=set(anchors)
    for c in covered:
        # Include all c+aQ/b with Q(r) divisible by b.
        for c3 in range(b+1):
            for c2 in range(-2*b,b*b+2*b+1):
                for c1 in range(-width*b,width*b+1):
                    if (c3*r*r+c2*r+c1)%b: continue
                    if compact and any(u%b for u in (c3,c2,c1)):
                        if c not in (b,0,1) or abs(c1)>2*b*b+2*b or abs(c2)>b*b+2*b: continue
                    if focused:
                        fractional=any(u%b for u in (c1,c2,c3))
                        if fractional and (not c3 or c not in (0,b)): continue
                        if not fractional and (c2 < -2*b or c2 > (b+3)*b): continue
                    if thin:
                        frac=any(u%b for u in (c1,c2,c3))
                        if frac and c1%b not in (0,1,b-1): continue
                        if not frac and c1//b%b not in (0,1,b-1) and abs(c1//b)>b: continue
                        if c in (1,-1) and c3 not in (0,b): continue
                    p=encode([b*c,c1,c2,c3])
                    if good(p): vs.add(p)
    vs=sorted(vs)
    if lazy:
        from abb_lazy import solve
        # Signed coefficient digits fit in radix 8192 even after one addition.
        def pack(v):
            cs=digits(v)
            assert all(abs(c)<2048 for c in cs)
            return sum(c*8192**i for i,c in enumerate(cs))
        status,kept,es,steps=solve([pack(v) for v in vs],
            [pack(anchors[v]) if v in anchors else 0 for v in vs])
        print(json.dumps(dict(b=b,r=r,a0=a0,width=width,columns=sorted(covered),vertices=len(vs),
            steps=steps,sat=status,core=len(kept),core_edges=len(es))),flush=True)
        if status is False:
            remap={j:i for i,j in enumerate(kept)}
            Path(__file__).with_name(f'abb_poly_{b}_{b}_{r}.json').write_text(json.dumps(dict(
                b=b,d=b,r=r,t0=t0,vertices=[shift(convert(vs[i]),-t0) for i in kept],
                edges=[[remap[i] for i in e] for e in es]),separators=(',',':')))
        return status
    idx={x:i for i,x in enumerate(vs)}
    groups={}
    for v in vs: groups.setdefault(digits(v)[0],[]).append(v)
    # All differences in each column are divisible by the indeterminate a.
    from array import array
    edges=array('I')
    with Cadical195() as solver:
        for i in range(len(vs)): solver.add_clause([-4*i-4,4*i+1,4*i+2,4*i+3])
        symmetry=()
        if focused and b*b in idx and b*(A+b) in idx:
            symmetry=(idx[b*b],idx[b*(A+b)])
            solver.add_clause([4*symmetry[0]+1])
            solver.add_clause([4*symmetry[1]+2])
        for ys in groups.values():
            for j,y in enumerate(ys):
                for k in range(j+1,len(ys)):
                    z=ys[k]
                    x=b*((z-y)//A)
                    if x not in anchors: continue
                    e=(idx[x],idx[y],idx[z])
                    for h in range(1,4): solver.add_clause([-4*i-h for i in e])
                    edges.extend(e)
        solver.conf_budget(120000)
        status=solver.solve_limited(assumptions=[4*i+4 for i in range(len(vs))])
        keep={(v-4)//4 for v in solver.get_core()} if status is False else set()
        keep.update(symmetry)
        if status:
            m=set(solver.get_model());colors=[next(h for h in range(1,4) if 4*i+h in m) for i in range(len(vs))]
            assert all(len({colors[i] for i in edges[j:j+3]})>1 for j in range(0,len(edges),3))
    print(json.dumps(dict(b=b,r=r,a0=a0,width=width,columns=sorted(covered),vertices=len(vs),edges=len(edges)//3,sat=status)),flush=True)
    if status is False:
        path=Path(__file__).with_name(f'abb_poly_{b}_{b}_{r}.json')
        # Convert in the original unshifted variable for the trim stage.
        ordered=sorted(keep)
        remap={v:i for i,v in enumerate(ordered)}
        polys=[shift(convert(vs[i]),-t0) for i in ordered]
        e=[]
        for j in range(0,len(edges),3):
            edge=edges[j:j+3]
            if all(i in keep for i in edge): e.append([remap[i] for i in edge])
        path.write_text(json.dumps(dict(b=b,d=b,r=r,t0=t0,vertices=polys,edges=e),separators=(',',':')))
    return status

if __name__=='__main__':
    p=argparse.ArgumentParser()
    for arg in ('b','r','t0','width'): p.add_argument(arg,type=int)
    p.add_argument('--columns',type=lambda s:set(map(int,s.split(','))))
    p.add_argument('--lazy',action='store_true')
    p.add_argument('--compact',action='store_true')
    p.add_argument('--focused',action='store_true')
    p.add_argument('--thin',action='store_true')
    a=p.parse_args()
    search(a.b,a.r,a.t0,a.width,a.columns,a.lazy,a.compact,a.focused,a.thin)
