"""Compare the actual residue-one proof inputs with the Round 2 product graph."""
import json
from collections import defaultdict
from fractions import Fraction
from math import comb
from pathlib import Path

from abb_product_region import RAD, cs, templates
from abb_check_symbolic import RADIX
from abb_closure import shift

ROOT = Path(__file__).resolve().parents[1]

def audit():
    a, b, labels, gaps = templates(1, 3, 2, 3)
    vectors = {v: cs(v) for v in labels}
    assert len(labels) == 59600
    records = []
    paths=[]
    for path in (ROOT/'lean/RadoNumbers/Certificates').glob('abb_symbolic_*.json'):
        k,d,start=map(int,path.stem.split('_')[-3:])
        if k==d and start%k==1:
            paths.append((k,start,path))
    for k,start,path in sorted(paths):
        g = json.loads(path.read_text())
        by_value = defaultdict(list)
        for label, p in vectors.items():
            co = [sum(p[j*5+i]*(k-3)**j for j in range(5)) for i in range(5)]
            by_value[sum(c*RAD**i for i,c in enumerate(co))].append(label)
        vertices = []
        lifts = {}
        for v in g['vertices']:
            p = [(v//RADIX**i) % RADIX for i in range(4)]
            u = shift(p, -((start-1)//k))  # coefficients in t = (a-1)/k
            f = [sum(Fraction(u[j]*comb(j,i)*(-1)**(j-i), k**j)
                     for j in range(i,4)) for i in range(4)]
            shifted = shift(u,2)
            images = by_value.get(sum(c*RAD**i for i,c in enumerate(shifted)), [])
            lifts[v] = images
            vertices.append(dict(label=v, t=u, a=list(map(str,f)), lifts=len(images)))
        lifted_edges = 0
        missing_with_vertices = 0
        for x,y,z in g['edges']:
            targets = set(lifts[z])
            if any(Y+gaps[X] in targets for X in lifts[x] if X in gaps for Y in lifts[y]):
                lifted_edges += 1
            elif lifts[x] and lifts[y] and lifts[z]:
                missing_with_vertices += 1
        records.append(dict(b=k,start=start,vertices=vertices,edges=len(g['edges']),
                            lifted_edges=lifted_edges, missing_with_vertices=missing_with_vertices))
        missing = [p for p in vertices if not p['lifts']]
        print(k,len(vertices),len(missing),lifted_edges,len(g['edges']),missing_with_vertices,
              [p['a'] for p in missing[:5]],flush=True)
    (ROOT/'experiments/round3_lift_diagnostic.json').write_text(json.dumps(records,separators=(',',':'))+'\n')

if __name__ == '__main__':
    audit()
