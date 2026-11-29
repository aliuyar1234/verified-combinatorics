"""Collect additional certified closures and publish the remaining labelled boards."""
from argparse import ArgumentParser
from pathlib import Path
import json
from mask_certificates import lean_row,lean_board
from certify_seeds import query_literal


def count(t):
    return 1+sum(count(s) for _,s in t[1])


def emit(k,board,t,out,stem,force=False):
    q,kids=t
    size=1
    branches=[]
    for j,(x,sub) in enumerate(kids):
        expr,cost=emit(k,board+[x],sub,out,f'{stem}b{j}')
        branches.append('('+lean_row(x)+','+expr+')')
        size+=cost
    expr=f'.node {query_literal(q)} [{",".join(branches)}]'
    if force or size>=32:
        b=lean_board(board)
        out.append(f'private theorem {stem} : Model 6 {k} {b} → False :=\n'+
                   f'  maskCheck_sound 6 {k} 32 _ ({expr}) (by decide +kernel)')
        return f'.known {b} {stem}',1
    return expr,size


if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('logs',type=Path)
    p.add_argument('frontier',type=Path)
    p.add_argument('lean',type=Path)
    p.add_argument('remaining',type=Path)
    a=p.parse_args()
    front=json.loads(a.frontier.read_text())
    header=['import RyserConjecture.MaskReplay','namespace RyserConjecture.Replay',
            'set_option maxRecDepth 100000','set_option maxHeartbeats 0',
            '''private structure Excluded (k : Nat) where
  board : Board
  closed : Model 6 k board → False''']
    still={}
    for k in (2,3,4):
        output=header.copy()
        proofs={}
        def remember(i,t):
            if i not in proofs or count(t)<count(proofs[i]): proofs[i]=t
        if k==4:
            for i,t in json.loads((a.logs/'front32.json').read_text()).items():remember(int(i),t)
        for cap,idx in ((2,1),(2,2),(4,0)):
            if k==cap:
                path=a.logs/f'compact-{cap}-{idx}.json'
                remember(idx,json.loads(path.read_text()))
        logs=(a.logs/f'deep{k}.jsonl').read_text().splitlines()
        if k==3: logs+=(a.logs/'isolated3.jsonl').read_text().splitlines()
        for line in logs:
            idx,n,t=line.split(' ',2)
            if t!='null':remember(int(idx),json.loads(t))
        still[str(k)]=[]
        params=[]
        for row in front[str(k)]:
            i=row['id']
            if i not in proofs:
                still[str(k)].append(i)
                continue
            name=f'deep{k}seed{i}'
            t=proofs[i]
            emit(k,row['rows'],t,output,name,True)
            params.append(f'⟨_,{name}⟩')
        output.append(f'private def deep{k}Proofs : List (Excluded {k}) := [{",".join(params)}]')
        output.append(f'def furtherCap{k} : List Board := deep{k}Proofs.map (·.board)')
        output.append(f'theorem furtherCap{k}_sound (A : Board) (h : A ∈ furtherCap{k}) (M : Model 6 {k} A) : False := by\n'+
                      '  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h\n  exact x.closed M')
        print(k,'closed',len(params),'open',len(still[str(k)]),'nodes',sum(map(count,proofs.values())))
        a.lean.with_name(f'{a.lean.stem}{k}.lean').write_text('\n\n'.join(output+['end RyserConjecture.Replay'])+'\n')
    a.lean.write_text(''.join(f'import RyserConjecture.{a.lean.stem}{k}\n' for k in (2,3,4)))
    a.remaining.write_text(json.dumps(still,separators=(',',':'))+'\n')
