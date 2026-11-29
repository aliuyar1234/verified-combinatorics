"""Round the SDP dual to rows of integers and nonnegative degree multipliers."""
import argparse
import json
from fractions import Fraction
import numpy as np
from ch_sdp import assemble, table


def certificate(mode, c, scale):
    gs, entries = table(5, mode)
    problem, threshold, handles = assemble(gs, entries, 5)
    threshold.value = float(c)
    problem.solve(solver='CLARABEL', max_threads=2)
    blocks = []
    for key, (labels, con) in handles.items():
        if key[0] == 'psd':
            eig, vec = np.linalg.eigh(con.dual_value)
            rows = np.rint(np.sqrt(eig.clip(0))[:,None] * vec.T * scale).astype(int)
            blocks.append(dict(kind='square', roots=key[1], type=key[2],
                               labels=list(map(int,labels)), rows=rows[rows.any(axis=1)].tolist()))
        else:
            values = np.rint(con.dual_value * scale**2).astype(int)
            weights = {int(i):int(w) for i,w in zip(labels,values) if w>0}
            blocks.append(dict(kind='degree' if key=='degree-base' else 'induction',
                               parents=0 if key=='degree-base' else key[1], weights=weights))
    return dict(n=5,p=c.numerator,q=c.denominator,blocks=blocks)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=('pure','induction'))
    parser.add_argument('threshold', type=Fraction)
    parser.add_argument('output')
    parser.add_argument('--scale', type=int, default=10000000)
    args=parser.parse_args()
    result=certificate(args.mode,args.threshold,args.scale)
    with open(args.output,'w') as f:
        json.dump(result,f,separators=(',',':'))
        f.write('\n')
