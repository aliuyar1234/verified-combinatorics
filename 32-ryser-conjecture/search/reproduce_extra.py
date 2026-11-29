"""Rebuild the additional frontiers and certificates after the two-step run."""
from pathlib import Path
import argparse
import json
import subprocess
import sys

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('logs',type=Path)
    args=parser.parse_args()
    logs=args.logs.resolve()
    path=Path(__file__).resolve().parent
    root=path.parent
    def run(script,*args,**kwargs):
        subprocess.run([sys.executable,'-B',path/script,*map(str,args)],check=True,**kwargs)
    for name,src in [('fast-tree','fast_tree.cpp'),('row-oracle','lookahead.cpp')]:
        subprocess.run(['c++','-O3','-std=c++17',path/src,'-o',logs/name],check=True)
    frontier=json.loads((path/'frontier.json').read_text())
    def job(k,n,e):
        return ' '.join(map(str,[e['id'],k,n]+sum(e['rows'],[])))+'\n'
    for k in (2,3,4):
        with (logs/f'deep{k}.jsonl').open('w') as out:
            subprocess.run([logs/'fast-tree'],text=True,stdout=out,
                           input=''.join(job(k,80,e) for e in frontier[str(k)]),check=True)
    e=next(e for e in frontier['3'] if e['id']==2)
    with (logs/'isolated3.jsonl').open('w') as out:
        subprocess.run([logs/'fast-tree'],text=True,stdout=out,input=job(3,20000,e),check=True)
    run('extend_frontier.py',logs,4,0,32,48,logs/'front32.json')
    for k,i in ((2,1),(2,2),(4,0)):
        run('compact.py',logs,k,i)
    run('extra_seeds.py',logs,path/'frontier.json',root/'lean/RyserConjecture/FurtherSeeds.lean',
        path/'remaining.json')

if __name__=='__main__':
    main()
