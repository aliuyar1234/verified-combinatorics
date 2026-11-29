"""Generate and trim CaDiCaL RUP proofs for concrete equation hypergraphs."""
import json
from pathlib import Path
import subprocess

from core_search import bound, triples

ROOT=Path(__file__).resolve().parents[1]
EXP=ROOT/'experiments'
LEAN=ROOT/'lean'
DATA=EXP/'certificates'
DATA.mkdir(exist_ok=True)

def certificate(row, *, graph=None, label=None):
    kind,a,b,n=(row[k] for k in ('kind','a','b','n'))
    name=label or f'{kind}_{a}_{b}'
    vertices=row["core"] if "core" in row else list(range(1,n+1))
    edges=sorted(set(triples(kind,a,b,vertices) if graph is None else graph))
    index={v:i for i,v in enumerate(vertices)}
    var=lambda v,c: 3*index[v]+c+1
    clauses=[[var(v,c) for c in range(3)] for v in vertices]
    for x,y,z in edges:
        for c in range(3):
            clauses.append(list(dict.fromkeys([-var(x,c),-var(y,c),-var(z,c)])))
    cnf=DATA/(name+'.cnf')
    lrat=DATA/(name+'.lrat')
    cnf.write_text(f'p cnf {3*len(vertices)} {len(clauses)}\n'+
                   ''.join(' '.join(map(str,cl))+' 0\n' for cl in clauses))
    proc=subprocess.run(['lake','env','cadical','--plain','--lrat','--no-binary','-q',str(cnf),str(lrat)],cwd=LEAN,capture_output=True)
    assert proc.returncode==20,(proc.returncode,proc.stdout,proc.stderr)
    learned={}
    for line in lrat.read_text().splitlines():
        parts=line.split()
        if parts[1]=='d': continue
        i,*data=map(int,parts)
        j=data.index(0)
        lits,parents=data[:j],data[j+1:-1]
        assert all(p>0 for p in parents)
        learned[i]=(lits,parents)
        if not lits: break
    last=i
    used={last}
    for i in reversed(learned):
        if i in used: used.update(learned[i][1])
    learned={i:v for i,v in learned.items() if i in used}
    # The public proof inputs contain just the initial vertices, edge list,
    # and the LRAT steps needed by the final empty clause.
    old_used=sorted(i for i in used if i<=len(clauses))
    active_edges=sorted({(i-1-len(vertices))//3 for i in old_used if i>len(vertices)})
    edges_keep=[edges[i] for i in active_edges]
    vertices_keep=sorted({v for e in edges_keep for v in e} | {vertices[i-1] for i in old_used if i<=len(vertices)})
    def newvar(l):
        v=vertices[(abs(l)-1)//3]
        return (1 if l>0 else -1)*(3*reindex[v]+(abs(l)-1)%3+1)
    # Some learned clauses mention unconstrained variables. Retain these
    # vertices too, preserving the original Boolean meanings of literals.
    vertices_keep=sorted(set(vertices_keep)|{vertices[(abs(l)-1)//3] for ls,_ in learned.values() for l in ls})
    reindex={v:i for i,v in enumerate(vertices_keep)}
    edge_index={e:i for i,e in enumerate(active_edges)}
    ids={}
    for i in old_used:
        if i<=len(vertices):
            ids[i]=reindex[vertices[i-1]]+1
        else:
            offset=i-1-len(vertices)
            ids[i]=len(vertices_keep)+3*edge_index[offset//3]+offset%3+1
    proof=[]
    for i,(lits,hints) in learned.items():
        ids[i]=len(vertices_keep)+3*len(edges_keep)+len(proof)+1
        proof.append([ids[i],[newvar(l) for l in lits],[ids[h] for h in hints]])
    payload=dict(vertices=vertices_keep,edges=edges_keep,proof=proof)
    (LEAN/'RadoNumbers'/'Certificates'/(name+'.json')).write_text(json.dumps(payload,separators=(',',':'))+'\n')
    cnf.unlink()
    lrat.unlink()
    print(name,len(vertices_keep),len(edges_keep),len(learned),sum(len(r) for _,r in learned.values()),flush=True)

if __name__=='__main__':
    import sys
    keys=set(sys.argv[1:])
    for key in sorted(keys):
        kind, aa, bb=key.split('_')
        a,b=int(aa),int(bb)
        source=EXP/(key+".jsonl")
        row=json.loads(source.read_text()) if source.exists() else dict(kind=kind,a=a,b=b,n=bound(kind,a,b))
        certificate(row)
