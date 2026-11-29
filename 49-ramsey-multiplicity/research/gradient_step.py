"""One projected step on fractional coarse pairs of the pinned 7680-block matrix.

Uses Emirhan Inan's k4struct.py from the revision in RESULTS.md on PYTHONPATH.
"""
import gzip
import hashlib
import json
import sys
from pathlib import Path
import numpy as np
from k4struct import Struct, from_dense


def main():
    source,out=map(Path,sys.argv[1:])
    assert hashlib.sha256(source.read_bytes()).hexdigest()=='cf3f08ce78ca9d31e74dacdf960cac7c9cff00344da67a23e74e4a783f630246'
    with gzip.open(source) as f: data=json.load(f)
    d=data['edge_probability_denominator']
    mat=np.array(data.pop('red_probability_numerators'),dtype=np.uint32)
    assert mat[0,2484]==mat[2484,0]==3241905
    mat[0,2484]=mat[2484,0]=3305133
    q=40
    coarse,nb,tile=from_dense(mat,q)
    blue=d-coarse
    blue[np.arange(192)[:,None],nb]=0
    red_model=Struct(coarse/d,nb,tile/d)
    blue_model=Struct(blue/d,nb,(d-tile)/d)
    grad=np.empty_like(tile)
    for a in range(192):
        def score(model):
            return model.S_rows(model.rows(a,range(q)),a)[:,nb[a]].transpose(1,0,2)
        grad[a]=score(red_model)-score(blue_model)
    blocks=mat.reshape(192,q,192,q)
    for i in range(192):
        for k,j in enumerate(nb[i]):
            if j<=i: continue
            other=list(nb[j]).index(i)
            g=(grad[i,k]+grad[j,other].T)/2
            value=np.rint(d*np.clip(blocks[i,:,j,:]/d-1e-5*g,0,1)).astype(np.uint32)
            blocks[i,:,j,:]=value
            blocks[j,:,i,:]=value.T
    mat.astype('<u4',copy=False).tofile(out)


if __name__=='__main__':
    main()
