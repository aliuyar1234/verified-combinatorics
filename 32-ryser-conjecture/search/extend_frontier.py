"""Try bounded forcing trees on the two-step frontier and save each closed tree."""
from pathlib import Path
import argparse
import json
import subprocess
from forcing import children
from seed_tree import read_seed


def scan(base,k,start,count,limit,out):
    seeds=[read_seed(s,6) for s in (base/f'projection-cap-{k}.txt').read_text().splitlines()
           if s.startswith('survivor')]
    frontier=[int(s.split()[0]) for s in (base/f'query2-{k}.txt').read_text().splitlines()
              if s.split()[1]=='open' and s.split()[0]!='total']
    oracle=subprocess.Popen([str(base/'row-oracle'),'queries'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    proofs={}
    for i in frontier[start:start+count]:
        nodes=0
        def tree(rows):
            nonlocal nodes
            if nodes>=limit: return None
            nodes+=1
            oracle.stdin.write(' '.join(map(str,[6,k,1,len(rows)]+[j for x in rows for j in x]))+'\n')
            oracle.stdin.flush()
            live,q=map(int,oracle.stdout.readline().split())
            if not live:
                vertices=[(p,v) for p,col in enumerate(zip(*rows)) for v in range(max(col)+1)]
                return [[v for j,v in enumerate(vertices) if q>>j&1],[]]
            query,xs=children(rows,k)
            kids=[]
            for x in xs:
                sub=tree(rows+[x])
                if sub is None:return None
                kids.append([x,sub])
            return [query,kids]
        result=tree(seeds[i])
        if result is not None:
            proofs[i]=result
            out.write_text(json.dumps(proofs,separators=(',',':')))
        print(i,'closed' if result is not None else 'limit',nodes,flush=True)
    oracle.stdin.close()
    oracle.wait()

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('base',type=Path)
    for arg in ('cap','start','count','limit'): p.add_argument(arg,type=int)
    p.add_argument('out',type=Path)
    a=p.parse_args()
    scan(a.base,a.cap,a.start,a.count,a.limit,a.out)
