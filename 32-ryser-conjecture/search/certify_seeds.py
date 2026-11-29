"""Independently reconstruct and certify the successful two-step searches."""
from pathlib import Path
from argparse import ArgumentParser
from forcing import patterns
from seed_tree import read_seed
from mask_certificates import lean_row, lean_board


def covering_query(rows,k):
    vertices=[(i,v) for i,c in enumerate(zip(*rows)) for v in sorted(set(c))]
    masks=[sum(1<<j for j,(i,v) in enumerate(vertices) if x[i]==v)
           for x in rows+patterns(rows,k)]
    masks=sorted(set(masks),key=lambda x:(x.bit_count(),x))
    def go(chosen,depth):
        missed=next((m for m in masks if not m&chosen),None)
        if missed is None:
            return chosen
        if depth:
            while missed:
                bit=missed&-missed
                sol=go(chosen|bit,depth-1)
                if sol is not None:
                    return sol
                missed^=bit
        return None
    sol=go(0,len(rows[0])-1)
    if sol is None:
        raise ValueError('unclosed child')
    return [v for j,v in enumerate(vertices) if sol>>j&1]


def query_literal(q):
    return '['+','.join(f'({i},{v})' for i,v in q)+']'


def certificate(seed,cap,mask):
    vertices=[(i,v) for i,c in enumerate(zip(*seed)) for v in range(max(c)+1)]
    q=[v for j,v in enumerate(vertices) if mask>>j&1]
    assert len(q)<=5 and all(any(row[i]==v for i,v in q) for row in seed)
    kids=[]
    for x in patterns(seed,cap):
        if all(x[i]!=v for i,v in q):
            leaf=covering_query(seed+[x],cap)
            kids.append(f'({lean_row(x)},.node {query_literal(leaf)} [])')
    return f'.node {query_literal(q)} [{",".join(kids)}]'


if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('logs',type=Path)
    p.add_argument('dest',type=Path)
    a=p.parse_args()
    src=['import RyserConjecture.MaskReplay','namespace RyserConjecture.Replay',
         'set_option maxRecDepth 100000','set_option maxHeartbeats 0']
    groups=[]
    for k in (1,2,3,4):
        seeds=[read_seed(line,6) for line in (a.logs/f'projection-cap-{k}.txt').read_text().splitlines()
               if line.startswith('survivor')]
        results=(a.logs/f'query2-{k}.txt').read_text().splitlines()
        assert results[-1].startswith('total') and len(results)==len(seeds)+1
        closed=[]
        for line in results[:-1]:
            idx,kind,_,mask=line.split()
            if kind=='open':
                continue
            seed=seeds[int(idx)]
            term=certificate(seed,k,int(mask))
            name=f'cap{k}Seed{idx}'
            src.append(f'private theorem {name} : Model 6 {k} {lean_board(seed)} → False :=\n'+
                       f'  maskCheck_sound 6 {k} 3 _ ({term}) (by decide +kernel)')
            closed.append((lean_board(seed),name))
        groups.append((k,closed))
    for k,closed in groups:
        boards=','.join(x for x,_ in closed)
        src.append(f'def eliminatedCap{k} : List Board := [{boards}]')
        arms=' | '.join(['e']*len(closed)+['e'])
        proof='\n'.join(f'  · exact {name} (e ▸ M)' for _,name in closed)
        src.append(f'theorem eliminatedCap{k}_sound (A : Board) (h : A ∈ eliminatedCap{k}) '+
                   f'(M : Model 6 {k} A) : False := by\n'+
                   f'  simp only [eliminatedCap{k},List.mem_cons] at h\n  rcases h with {arms}\n'+proof+'\n  · cases e')
    src.append('end RyserConjecture.Replay')
    a.dest.write_text('\n\n'.join(src)+'\n')
