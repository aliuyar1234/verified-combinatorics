"""Search coarse block weights by exact line restriction with floating coefficients."""
import sys
import numpy as np
from numpy.polynomial import Polynomial
from pathlib import Path

def search(terms, path):
    r=np.fromfile(terms,dtype=[('ids','u1',(4,)),('value','=f8')])
    ids=r['ids'].astype(np.int32).T
    coeff=r['value']/float(7680**4*2**144)
    mass=np.ones(192)
    for step in range(8):
        weighted=coeff*np.prod(mass[ids],axis=0)
        g=sum(np.bincount(k,weights=weighted/mass[k],minlength=192) for k in ids)
        h=np.zeros((192,192))
        for i in range(4):
            for j in range(i):
                a,b=ids[i],ids[j]
                h+=np.bincount(192*a+b,weights=weighted/(mass[a]*mass[b]),minlength=192**2).reshape(192,192)
        h=h+h.T
        h-=h.mean(axis=0)
        h-=h.mean(axis=1)[:,None]
        values,basis=np.linalg.eigh(h)
        g-=g.mean()
        directions=[-g]
        if values[0]<-1e-13:
            directions.append(basis[:,0])
        inv=np.where(values>1e-13,1/np.maximum(values,1e-13),0)
        directions.append(-basis@(inv*(basis.T@g)))
        best=0.
        candidate=mass
        for v in directions:
            v=v-v.mean()
            if max(abs(v))==0: continue
            v=v/max(abs(v))
            a,b,c,d=(v/mass)[ids]
            # Drop the constant to retain small improvements.
            poly=Polynomial([0,v@g, v@h@v/2,
                weighted@(a*b*(c+d)+(a+b)*c*d),weighted@(a*b*c*d)])
            lo=max(-mass[v>0]/v[v>0])*0.95
            hi=min(-mass[v<0]/v[v<0])*0.95
            for t in [lo,hi,*[x.real for x in poly.deriv().roots() if abs(x.imag)<1e-12]]:
                if lo<=t<=hi and poly(t)<best:
                    best=poly(t)
                    candidate=mass+t*v
        mass=candidate
        print(step,'change',best,'smallest eigenvalue',values[0],flush=True)
        if best>=-1e-18:break
    np.savetxt(path,np.rint(2**24*mass).astype(np.int64),fmt='%d')

if __name__=='__main__':
    search(*sys.argv[1:])
