"""Choose a closing query with few children; validate deeper calls in C++."""
from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
import json
import subprocess
from forcing import patterns
from seed_tree import read_seed
from certify_seeds import covering_query


def compact(rows,k,depth,test):
    if depth==1:
        return [covering_query(rows,k),[]]
    r=len(rows[0])
    vertices=[(i,v) for i,c in enumerate(zip(*rows)) for v in sorted(set(c))]
    candidates=patterns(rows,k)
    allrows=rows+candidates
    masks=[sum(1<<j for j,x in enumerate(allrows) if x[i]==v) for i,v in vertices]
    required=(1<<len(rows))-1
    full=(1<<len(allrows))-1
    options=[]
    for q in combinations(range(len(vertices)),r-1):
        covered=masks[q[0]]|masks[q[1]]|masks[q[2]]|masks[q[3]]|masks[q[4]]
        if covered & required != required: continue
        options.append(((full^covered).bit_count(),q))
    options.sort()
    bad=0
    good=set()
    for cost,q in options:
        covered=masks[q[0]]|masks[q[1]]|masks[q[2]]|masks[q[3]]|masks[q[4]]
        if bad & ~covered: continue
        trial=[]
        bits=(full^covered)>>len(rows)
        while bits:
            b=bits&-bits
            idx=b.bit_length()-1
            if idx not in good:
                child=rows+[candidates[idx]]
                if test(child,k,depth-1):
                    bad|=b<<len(rows)
                    break
                good.add(idx)
            trial.append(idx)
            bits^=b
        else:
            return [[vertices[j] for j in q],
                    [[candidates[i],compact(rows+[candidates[i]],k,depth-1,test)] for i in trial]]
    raise ValueError('no closing query')


if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('base',type=Path)
    p.add_argument('cap',type=int)
    p.add_argument('seed',type=int)
    a=p.parse_args()
    seeds=[read_seed(l,6) for l in (a.base/f'projection-cap-{a.cap}.txt').read_text().splitlines() if l.startswith('survivor')]
    proc=subprocess.Popen([str(a.base/'row-oracle')],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    def test(rows,k,d):
        proc.stdin.write(' '.join(map(str,[len(rows[0]),k,d,len(rows)]+[j for x in rows for j in x]))+'\n')
        proc.stdin.flush()
        verdict=proc.stdout.readline().strip()
        if verdict not in ('0','1'):raise RuntimeError('row oracle stopped')
        return verdict=='1'
    q=compact(seeds[a.seed],a.cap,3,test)
    (a.base/f'compact-{a.cap}-{a.seed}.json').write_text(json.dumps(q))
    proc.stdin.close()
    proc.wait()
