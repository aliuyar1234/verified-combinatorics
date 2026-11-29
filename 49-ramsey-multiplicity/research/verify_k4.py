"""Replay the stored K4 witness and compare the counter with literal ordered tuples."""
import gzip
import hashlib
import itertools
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
EXPECTED = Fraction(
    11578447828143476957935441983670815186184961547502217096069098967326841858657090381309,
    384170364850290433466641643658998818671185573722921755464999863920087800592319119360000)
BASE = Fraction(73070278155526479765345578606645339095483962096083909137,
                2424455836135488232949728695296387575646833376892026880000)


def run(exe, raw, m, q, d, mass_file):
    lines=subprocess.check_output([exe,raw,str(m),str(q),str(d),mass_file],text=True).splitlines()
    assert len(lines)==2
    return tuple(map(int,lines))


def controls(exe, work):
    rng=np.random.default_rng(813)
    for test in range(12):
        m,q=3,2+(test%2)
        d=2**24
        # Vary the topology of the fractional coarse edges, with loops allowed.
        r=np.zeros((m*q,m*q),dtype=np.uint32)
        for a in range(m):
            for b in range(a+1):
                tile=rng.integers(d+1,size=(q,q),dtype=np.uint32)
                if a==b: tile=np.tril(tile)+np.tril(tile,-1).T
                typ=test if test<3 else rng.integers(3)
                if typ<2:tile[:]=d*typ
                r[a*q:a*q+q,b*q:b*q+q]=tile
                r[b*q:b*q+q,a*q:a*q+q]=tile.T
        mass=[int(x) for x in rng.integers(1,1000,m)]
        raw=work/'control.bin'
        r.tofile(raw)
        mw=work/'control.masses'
        mw.write_text(' '.join(map(str,mass)))
        result=run(exe,raw,m,q,d,mw)
        totals=[0,0]
        for seq in itertools.product(range(m*q),repeat=4):
            weight=1
            for v in seq: weight*=mass[v//q]
            a=b=weight
            for i,j in itertools.combinations(seq,2):
                w=int(r[i,j])
                a*=w
                b*=d-w
            totals[0]+=a
            totals[1]+=b
        assert tuple(totals)==result


def main():
    exe=Path(sys.argv[1]).resolve()
    work=ROOT/'tmp'
    work.mkdir(exist_ok=True)
    controls(exe,work)
    source=ROOT/'research/witnesses'
    with gzip.open(source/'k4.u32le.gz') as f:
        raw=f.read()
    assert hashlib.sha256(raw).hexdigest()=='ade300dbf4a881cf061e7f92568df016c1f0b55722c9950c9d46fe98556532f5'
    mat=np.frombuffer(raw,dtype='<u4').reshape(7680,7680)
    binary=work/'verified-k4.bin'
    mat.astype(np.uint32,copy=False).tofile(binary)
    mw=source/'k4.masses'
    mass=list(map(int,mw.read_text().split()))
    assert len(mass)==192 and min(mass)>0
    red,blue=run(exe,binary,192,40,2**24,mw)
    density=Fraction(red+blue,(40*sum(mass))**4*2**144)
    assert density==EXPECTED and density<BASE
    print('red',red,'blue',blue,'density',density,'improvement',BASE-density,sep='\n')


if __name__=='__main__':
    main()
