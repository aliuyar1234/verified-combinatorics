"""Independent integer-coefficient and reverse unit propagation audit of the saved graphs."""
from pathlib import Path
import json

RADIX = 1 << 24

def audit(path):
    g=json.loads(path.read_text())
    homogeneous=path.stem.startswith('abb_homogeneous_')
    concrete=not homogeneous and not path.stem.startswith('abb_symbolic_')
    vs=g['vertices']
    if concrete:
        kind,a,b=path.stem.split('_')
        assert kind=='abb'
        a,b=int(a),int(b)
        endpoint=a**3+a*a+(2*b+1)*a+1
        assert all(1<=v<=endpoint for v in vs)
        assert all(a*x+b*y==b*z for x,y,z in g['edges'])
    else:
        b,d,r=(1,1,1) if homogeneous else map(int,path.stem.split('_')[-3:])
        cap=[14,20,8,1] if homogeneous else [r**3+r*r+(2*b+1)*r+1,
            d*(3*r*r+2*r+2*b+1),d*d*(3*r+1),d**3]
        polys={v:[v%RADIX,v//RADIX%RADIX,v//RADIX**2%RADIX,v//RADIX**3] for v in vs}
        assert all(p[0]>0 and all(0<=x<=y for x,y in zip(p,cap)) for p in polys.values())
        for x,y,z in g['edges']:
            X,Y,Z=polys[x],polys[y],polys[z]
            assert all((r*X[j] if j<4 else 0)+(d*X[j-1] if j else 0)
                       +(b*(Y[j]-Z[j]) if j<4 else 0)==0 for j in range(5))
    if not homogeneous:
        if concrete:
            required=[b*b,endpoint-a*b,endpoint]
        else:
            encoded=sum(c*RADIX**i for i,c in enumerate(cap))
            required=[b*b,encoded-b*r-b*d*RADIX,encoded]
        assert required in g['edges'], f'missing necessary endpoint edge in {path.name}'
    assert len(vs)==len(set(vs))
    pos={v:3*i+1 for i,v in enumerate(vs)}
    clauses=[None]+[[pos[v]+i for i in range(3)] for v in vs]
    for x,y,z in g['edges']:
        for c in range(3): clauses.append(list(dict.fromkeys(-pos[v]-c for v in (x,y,z))))
    for label,lits,parents in g['proof']:
        assert label==len(clauses)
        units={-j for j in lits}
        for h in parents:
            unknown=[l for l in clauses[h] if -l not in units]
            if not unknown: break
            assert len(unknown)==1
            units.add(unknown[0])
        else: raise ValueError(f'no conflict at clause {label}')
        clauses.append(lits)
    assert clauses[-1]==[]
    print(json.dumps(dict(file=path.name,vertices=len(vs),triples=len(g['edges']),
        learned=len(g['proof']),bounds=True,identities=True,rup=True,**({} if homogeneous else {'endpoint_edge':True}))),flush=True)

if __name__=='__main__':
    root=Path(__file__).resolve().parents[1]/'lean/RadoNumbers/Certificates'
    import sys
    paths=list(map(Path,sys.argv[1:])) if sys.argv[1:] else sorted([*root.glob('abb_symbolic_*.json'),*root.glob('abb_homogeneous_*.json')])
    for path in paths: audit(path)
