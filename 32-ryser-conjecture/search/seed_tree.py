"""Try further forcing from a projection survivor printed by projection.cpp."""
import argparse
from collections import Counter
import re
from forcing import children


def read_seed(line,rank):
    cols=[list(map(int,c.split())) for c in re.findall(r'\[([^\]]+)\]',line)]
    return [tuple(next(j for j,b in enumerate(c) if b & (1<<i)) for c in cols)+(i,i)
            for i in range(rank)]


def solve(seed,cap,limit):
    tally=Counter()
    def go(rows):
        if tally['expanded'] >= limit:
            tally['unexpanded']+=1
            return
        tally['expanded']+=1
        q,xs=children(rows,cap)
        if not xs:
            tally['closed']+=1
        for x in xs:
            go(rows+[x])
    go(seed)
    return tally


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('file')
    p.add_argument('rank',type=int)
    p.add_argument('cap',type=int)
    p.add_argument('limit',type=int)
    p.add_argument('--start',type=int,default=0)
    p.add_argument('--count',type=int,default=1)
    a=p.parse_args()
    survivors=[line for line in open(a.file) if line.startswith('survivor')]
    for i in range(a.start,min(a.start+a.count,len(survivors))):
        seed=read_seed(survivors[i],a.rank)
        print(i,seed,dict(solve(seed,a.cap,a.limit)),flush=True)
