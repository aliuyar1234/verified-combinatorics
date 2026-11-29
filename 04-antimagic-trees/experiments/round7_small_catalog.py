"""Build full block witnesses from admitted signed cores and residual packets."""
import argparse
import ast
import json
import re
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import permutations
from pathlib import Path

from generate_three_sibling_supply import packing
from round4_two_swaps_table import TABLE
from round7_small_profiles import configurations, full_assignment

ROOT = Path(__file__).resolve().parents[1]


def catalog():
    data = []
    for row in json.loads(TABLE.read_text()):
        inc, swap, blocks = row['witness']
        data.append((row['modulus'],inc,swap,[(o,p,b) for (o,p,_),b in zip(row['shape'],blocks)]))
    s=(ROOT/'lean/AntimagicTrees/FourProfileRows.lean').read_text()
    for _, inc, swap, blocks in re.findall(r'private def profile\d+Reserve[23] : SignedCore 4 := ⟨0,(\[[^\]]*\]),fun i => (\[[^\]]*\])\[i.val\]!,fun i => (\[[^\]]*\])\[i.val\]!,\[(.*?)\]⟩$',s,re.M):
        rows=[(-1 if o=='none' else int(o[5:]),ast.literal_eval(p),ast.literal_eval(b))
              for o,p,b in re.findall(r'⟨(none|some \d+),(\[[^\]]*\]),\d+,(\[[^\]]*\])⟩',blocks)]
        data.append((0,ast.literal_eval(inc),ast.literal_eval(swap),rows))
    table=defaultdict(dict)
    for mod,inc,swap,rows in data:
        for ren in permutations(range(4)):
            named=sorted((ren[o] if o>=0 else -1,tuple(sorted(ren[i] for i in p)),tuple(b))
                         for o,p,b in rows if b)
            shape=tuple((o,p,len(b)) for o,p,b in named)
            topology=tuple((o,p) for o,p,_ in named if o>=0 or p)
            values=tuple(inc[ren.index(i)] for i in range(4))
            partners=tuple(ren[swap[ren.index(i)]] for i in range(4))
            table[topology][mod,shape]=(mod,values,partners,named)
    return table


@lru_cache(None)
def suffix(q,e,need):
    return packing(q,set(range(e+1,q//2+1)),need)


def reuse(q,rows,table):
    required=tuple(sorted((o,p) for o,p,w in rows if o>=0 or p))
    locations={(o,p):i for i,(o,p,w) in enumerate(rows) if o>=0 or p}
    for mod,val,perm,core in table[required].values():
        if mod not in (0,q):continue
        e=sum(len(b) for _,_,b in core)//2
        if 2*e>=q:continue
        data=[[] for _ in rows]
        spare=[i for i,(o,p,w) in enumerate(rows) if o<0 and not p]
        for o,p,b in core:
            if o<0 and not p:
                index=next((i for i in spare if rows[i][2]>=len(b) and rows[i][2]-len(b)!=1),None)
                if index is None:break
                spare.remove(index)
            else:
                index=locations[o,p]
            if rows[index][2]<len(b) or rows[index][2]-len(b)==1:break
            data[index]=list(b)
        else:
            residual=[w-len(b) for (_,_,w),b in zip(rows,data)]
            need=sum(w%2 for w in residual)//2
            triples=suffix(q,e,need)
            if triples is None:continue
            used=set(range(1,e+1))
            packets=[]
            for a,b,c in triples:
                t=(a,b,-c if a+b==c else c)
                packets.extend([t,tuple(-x for x in t)])
                used.update((a,b,c))
            remaining=list(set(range(1,q//2+1))-used)
            for row,k in zip(data,residual):
                if k%2:
                    row.extend(packets.pop())
                    k-=3
                for _ in range(k//2):
                    x=remaining.pop()
                    row.extend((x,-x))
            return tuple(x%q for x in val),perm,[[x%q for x in b] for b in data]


def verify(q,rows,witness):
    inc,swap,blocks=witness
    assert len(set(inc))==4 and sorted(swap)==list(range(4))
    assert len(rows)==len(blocks)
    assert sorted(x for block in blocks for x in block)==list(range(1,q))
    for (o,pins,w),b in zip(rows,blocks):
        assert len(b)==w and all(inc[i] in b for i in pins)
        if o<0:assert sum(b)%q==0
        else:assert (inc[o]+sum(b))%q==inc[swap[o]]


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--solve',action='store_true')
    parser.add_argument('--from-order',type=int,default=11)
    args=parser.parse_args()
    table=catalog()
    for q in range(args.from_order,56,2):
        counts=Counter()
        for key,p,t,rows in configurations(q):
            witness=reuse(q,rows,table)
            if witness: counts['catalog']+=1
            elif args.solve:
                witness=full_assignment(q,rows)
                if witness:counts['modular']+=1
                else:counts['failed']+=1;print('failed',q,key,p,t,flush=True)
            else:counts['missing']+=1
            if witness:verify(q,rows,witness)
        print(q,dict(counts),flush=True)
