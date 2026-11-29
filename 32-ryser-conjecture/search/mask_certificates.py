"""Emit dependency-ordered Lean proof blocks for a finite forcing tree."""
import argparse
from functools import lru_cache
from pathlib import Path
from forcing import children

def lean_row(row):
    return '['+','.join(map(str,row))+']'

def lean_board(rows):
    return '['+','.join(lean_row(x) for x in reversed(rows))+']'

@lru_cache(None)
def canonical_children(rows,k):
    q,xs=children(rows,k)
    return q,xs

def extensions(rows,k):
    if not rows:
        return [], [(0,)*5]
    cols=list(zip(*rows))
    order=sorted(range(len(cols)),key=cols.__getitem__)
    reordered=tuple(zip(*(cols[i] for i in order)))
    q,xs=canonical_children(reordered,k)
    inverse=[order.index(i) for i in range(len(order))]
    return [(order[i],v) for i,v in q],[tuple(x[i] for i in inverse) for x in xs]

def generate(k,seed,filename,chunk):
    declarations=['import RyserConjecture.MaskReplay','namespace RyserConjecture.Replay',
                  'set_option maxRecDepth 100000','set_option maxHeartbeats 0']
    n=0
    blocks=0
    def walk(rows):
        nonlocal n,blocks
        n+=1
        q,xs=extensions(rows,k)
        size=1
        kids=[]
        for x in xs:
            item,cost=walk(rows+[x])
            kids.append(f'({lean_row(x)},{item})')
            size+=cost
        pairs=','.join(f'({i},{j})' for i,j in q)
        term=f'.node [{pairs}] [{",".join(kids)}]'
        if size>=chunk or rows==seed:
            name='fiveReplay' if rows==seed else 'segment'+str(blocks)
            keyword='theorem' if rows==seed else 'private theorem'
            board=lean_board(rows)
            declarations.append(f'{keyword} {name} : Model 5 {k} {board} → False :=\n'+
                f'  maskCheck_sound 5 {k} 32 _ ({term}) (by decide +kernel)')
            blocks+=1
            term=f'.known {board} {name}'
            size=1
        return term,size
    walk(seed)
    declarations+=['end RyserConjecture.Replay']
    filename.write_text('\n\n'.join(declarations)+'\n')
    print('nodes',n,'segments',blocks,'bytes',filename.stat().st_size,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('dest',type=Path)
    p.add_argument('--pilot',action='store_true')
    p.add_argument('--chunk',type=int,default=32)
    a=p.parse_args()
    if a.pilot:
        generate(1,[(0,)*5,(0,1,1,1,1)],a.dest,a.chunk)
    else:
        generate(3,[],a.dest,a.chunk)
