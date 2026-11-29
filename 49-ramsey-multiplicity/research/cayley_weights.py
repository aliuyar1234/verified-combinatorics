"""Projected search on Z3 x F2^k with numerical gradients of rooted K4 density."""
import sys
from pathlib import Path
import numpy as np
from scipy.optimize import minimize


def start(n,seed):
    x=np.arange(n); k=n//3
    a=x//k; lo=x%64; pos=lo%16
    inside=np.isin(pos,[0,1,2,4,8,15]); outside=1-inside
    s=np.where((lo&16)>0,np.where(a==0,32/41*inside,outside),
       np.where(a==0,np.where((lo&32)==0,outside,np.where(pos==0,22/41,inside)),
                      np.where((lo&32)==0,inside,outside))).astype(float)
    rep=np.minimum(x,(-a%3)*k+x%k)
    idx=(a[:,None]-a[None,:])%3*k+((x%k)[:,None]^(x%k)[None,:])
    rng=np.random.default_rng(seed)
    s=s[:2*k].copy()
    free=(s>0)&(s<1)
    s[free]=np.clip(s[free]+rng.uniform(-0.35,0.35,free.sum()),0,1)
    return s,rep,idx

def objective(s,rep,idx):
    n=len(rep); r=s[rep]
    result=0.; grad=np.zeros(n)
    mat=r[idx]
    for w,m,sign in ((r,mat,1),(1-r,1-mat,-1)):
        u=m*w[None,:]
        score=np.sum((u@m)*u,axis=1)/n**3
        result+=w@score
        grad+=sign*6*score
    return result,np.bincount(rep,weights=grad,minlength=len(s))

if __name__=='__main__':
    n,seed=map(int,sys.argv[1:3]); x,rep,idx=start(n,seed)
    def scaled(s):
        v,g=objective(s,rep,idx)
        return v*n,g*n
    res=minimize(scaled,x,jac=True,bounds=[(0,1)]*len(x),method='L-BFGS-B',
        options={'ftol':1e-15,'gtol':1e-11,'maxiter':300})
    print(n,seed,res.nit,res.fun/n,res.message,flush=True)
    np.save(Path(sys.argv[3]),res.x)
