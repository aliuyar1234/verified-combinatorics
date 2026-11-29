"""Generate a compact list of forcing queries. Child order is lexicographic."""
from argparse import ArgumentParser
from pathlib import Path
from forcing import children


def generate(rank, overlap, seed):
    size = 0
    def tree(rows):
        nonlocal size
        size += 1
        if not rows:
            query, extensions = [], [(0,)*rank]
        else:
            query, extensions = children(rows,overlap)
        kids = [tree(rows+[x]) for x in extensions]
        pairs = ','.join('(%d,%d)' % (i,j) for i,j in query)
        return f'.node [{pairs}] [{",".join(kids)}]'
    expression=tree(seed)
    print('nodes',size,'bytes',len(expression),flush=True)
    return expression


if __name__ == '__main__':
    p=ArgumentParser()
    p.add_argument('rank',type=int)
    p.add_argument('overlap',type=int)
    p.add_argument('dest',type=Path)
    p.add_argument('--empty',action='store_true')
    a=p.parse_args()
    seed=[] if a.empty else [(0,)*a.rank,(0,)*a.overlap+(1,)*(a.rank-a.overlap)]
    term=generate(a.rank,a.overlap,seed)
    board=[list(x) for x in reversed(seed)]
    a.dest.write_text('import RyserConjecture.Replay\nopen RyserConjecture.Replay\n'+
        'set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'+
        f'private def cert : Tree := {term}\n'+
        f'example : check {a.rank} {a.overlap} 24 {board} cert = true := by decide +kernel\n')
