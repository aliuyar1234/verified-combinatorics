"""Try to realize an already-refuted abstract graph at another sharp endpoint.
Every interval and equation is a linear integer constraint at the chosen ratio.
A realization may identify labels, as required by the parameterized lemma."""
import json
import sys
from pathlib import Path
import z3

def solve(source,a,b):
    g=json.loads(source.read_text()); n=a**3+a*a+(2*b+1)*a+1
    vs=g['vertices']; idx={v:i for i,v in enumerate(vs)}
    xs=[z3.Int(f'v{i}') for i in range(len(vs))]
    s=z3.Solver();s.set(timeout=60000)
    s.add(*(z3.And(x>=1,x<=n) for x in xs))
    for x,y,z in g['edges']:
        s.add(a*xs[idx[x]]+b*xs[idx[y]]==b*xs[idx[z]])
    status=s.check()
    row=dict(source=source.stem,a=a,b=b,status=str(status))
    if status==z3.sat:
        vals=[s.model().eval(x).as_long() for x in xs]
        assert all(a*vals[idx[x]]+b*vals[idx[y]]==b*vals[idx[z]] for x,y,z in g['edges'])
        assert all(1<=v<=n for v in vals)
        row.update(vertices=len(set(vals)),max=max(vals))
    print(json.dumps(row),flush=True)
if __name__=='__main__':
    root=Path(__file__).resolve().parents[1]/'lean/RadoNumbers/Certificates'
    for pair in sys.argv[2:]: solve(root/(sys.argv[1]+'.json'),*map(int,pair.split(',')))
