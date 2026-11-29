"""Six-point dual search. Lift each five-point dual block separately and
optimize additional small Gram matrices at 0, 2 and 4 labeled roots."""
import argparse
import itertools as it
import json
from collections import defaultdict
from pathlib import Path

import cvxpy as cp
import numpy as np
from ch_sdp import graphs, decode, perms, codes, flags, rooted
from ch_check import compile_blocks, digits, encode, flag, pairs


def five_scores(cert, thresholds):
    blocks=compile_blocks(cert)
    keys=list(blocks)
    scores={c:{} for c in thresholds}
    for g in graphs(5):
        a=digits(g,5)
        orbit={encode(a,v) for v in it.permutations(range(5))}
        columns=np.zeros((len(keys),2))
        for x in orbit:
            a=digits(x,5)
            for k,key in enumerate(keys):
                block=blocks[key]
                if key[0]=='square':
                    _,r,typ=key
                    v=tuple(range(5)); m=(5-r)//2
                    if encode(a,v[:r])!=typ: continue
                    i=flag(encode(a,v[:r+m]),r+m,r)
                    j=flag(encode(a,v[:r]+v[r+m:r+2*m]),r+m,r)
                    columns[k,0]+=block[i,j]
                elif key[0]=='degree':
                    w=block.get(flag(encode(a,range(4)),4,1),0)
                    columns[k]+=(w*(a[0][-1]==1),w)
                else:
                    _,r=key
                    if not any(all(i==j or a[i][j]==1 for i in range(r)) for j in range(4)):
                        continue
                    rel=[a[i][-1] for i in range(r)]
                    if all(t==1 for t in rel): continue
                    w=block.get(encode(a,range(4)),0)
                    columns[k]+=(w*(2 not in rel),w)
        for c in thresholds:
            scores[c][g]=(columns[:,0]-c*columns[:,1])/len(orbit)/10**16
    return scores


def design(thresholds):
    cert=json.loads(Path(__file__).with_name('ind3419.json').read_text())
    five=five_scores(cert,thresholds)
    v=perms(6)
    gs=graphs(6)
    samples=np.array(list(it.combinations(range(6),5)))
    lift={c:[] for c in thresholds}
    grams=defaultdict(list)
    three=np.array(graphs(3))
    types=[0, sum(3**i for i in range(6))]
    for g in gs:
        a=decode(g,6)
        deck=rooted(5,0)[codes(a,samples)]
        for c in thresholds:
            lift[c].append(np.mean([five[c][h] for h in deck],axis=0))
        def add(key,l,r,dim,mask):
            grams[key].append(np.bincount((l*dim+r)[mask],minlength=dim*dim)/720)
        add((0,0),np.searchsorted(three,flags(a,v[:,:3],0)),
            np.searchsorted(three,flags(a,v[:,3:],0)),len(three),np.ones(720,bool))
        def pairclass(free):
            rel=a[v[:,:2,None],v[:,None,free]]==1
            union=rel.any(axis=1).sum(axis=1)
            both=rel.all(axis=1).sum(axis=1)
            edge=a[v[:,free[0]],v[:,free[1]]]!=0
            return (union*(union+1)//2+both)*2+edge
        l,r=pairclass([2,3]),pairclass([4,5])
        for t in (0,1):
            add((2,t),l,r,12,a[v[:,0],v[:,1]]==t)
        def ext(j):
            rel=a[v[:,:4],v[:,j,None]]
            out=(rel==1).sum(axis=1)
            total=(rel!=0).sum(axis=1)
            return total*(total+1)//2+out
        l,r=ext(4),ext(5)
        root=codes(a,v[:,:4])
        for t in types:
            add((4,t),l,r,15,root==t)
    return lift,grams


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('thresholds',nargs='+',type=float)
    args=parser.parse_args()
    lift,grams=design(args.thresholds)
    for c,projected in lift.items():
        proj=np.array(projected)
        proj /= np.maximum(1e-30,np.abs(proj).max(axis=0))
        weights=cp.Variable(proj.shape[1],nonneg=True)
        slack=cp.Variable()
        constraints=[cp.sum(weights)==1]
        expr=proj @ weights
        for key,gram in grams.items():
            mat=np.array(gram)
            dim=round(mat.shape[1]**.5)
            Q=cp.Variable((dim,dim),PSD=True)
            expr=expr+mat @ cp.vec(Q,order='C')
        problem=cp.Problem(cp.Minimize(slack),constraints+[expr<=slack])
        result=problem.solve(solver='CLARABEL',max_threads=2,tol_gap_abs=1e-10,tol_feas=1e-10)
        print(c,problem.status,'maximum coefficient',result,flush=True)
