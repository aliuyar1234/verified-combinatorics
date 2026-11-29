"""Independent exact verifier. Uses only the Python standard library."""
import itertools as it
import json
from functools import cache
from fractions import Fraction
import argparse


@cache
def pairs(n):
    return tuple(it.combinations(range(n), 2))


def digits(code, n):
    a = [[0]*n for _ in range(n)]
    for i, j in pairs(n):
        code, x = divmod(code,3)
        a[i][j] = x
        a[j][i] = (-x)%3
    return a


def encode(a, v):
    return sum(a[v[i]][v[j]] * 3**k for k,(i,j) in enumerate(pairs(len(v))))


@cache
def flag(code, n, roots):
    a = digits(code,n)
    return min(encode(a,(*range(roots),*tail))
               for tail in it.permutations(range(roots,n)))


def compile_blocks(cert):
    blocks = {}
    for b in cert['blocks']:
        if b['kind'] != 'square':
            weights = {int(i):w for i,w in b['weights'].items()}
            assert all(type(w) is int and w>=0 for w in weights.values())
            blocks[b['kind'],b['parents']] = weights
            continue
        labels, rows = b['labels'], b['rows']
        assert len(set(labels))==len(labels)
        assert all(len(row)==len(labels) and all(type(v) is int for v in row) for row in rows)
        blocks['square',b['roots'],b['type']] = {
            (x,y):sum(row[i]*row[j] for row in rows)
            for i,x in enumerate(labels) for j,y in enumerate(labels)}
    return blocks


def tuplescore(a, c, blocks):
    n,p,q = c['n'],c['p'],c['q']
    v = tuple(range(n))
    score = 0
    for r in range(n-1):
        m = (n-r)//2
        gram = blocks.get(('square',r,encode(a,v[:r])))
        if gram is not None:
            l = flag(encode(a,v[:r+m]),r+m,r)
            h = flag(encode(a,v[:r]+v[r+m:r+2*m]),r+m,r)
            score += q*gram.get((l,h),0)
    code = encode(a,v[:-1])
    score += blocks['degree',0].get(flag(code,n-1,1),0)*(q*(a[0][-1]==1)-p)
    for k in range(1,n):
        weights = blocks.get(('induction',k))
        if not weights or code not in weights:
            continue
        if any(all(i==j or a[i][j]==1 for i in range(k)) for j in range(n-1)):
            outgoing = [a[i][-1] for i in range(k)]
            if any(d!=1 for d in outgoing):
                score += weights[code]*(q*(2 not in outgoing)-p)
    return score


def check(c, critical=False):
    n,p,q=c['n'],c['p'],c['q']
    assert n==5 and 0<p and 0<q and 10000*p<3465*q
    blocks=compile_blocks(c)
    seen=set()
    maxima=[]
    labeled=0
    critical_rows=[]
    zero_threshold = dict(c,p=0,q=1)
    for code in range(3**len(pairs(n))):
        if code in seen:
            continue
        a=digits(code,n)
        if any(a[i][j]==a[j][k]==a[k][i]==1
               for i,j,k in it.permutations(range(n),3)):
            continue
        orbit={encode(a,v) for v in it.permutations(range(n))}
        seen.update(orbit)
        labeled+=len(orbit)
        matrices=[digits(x,n) for x in orbit]
        total=sum(tuplescore(m,c,blocks) for m in matrices)
        if critical:
            # The orbit sum before denominator clearing is A - c B.
            a=sum(tuplescore(m,zero_threshold,blocks) for m in matrices)
            b,rem=divmod(q*a-total,p)
            assert rem==0 and b>=0
            if b:
                critical_rows.append((Fraction(a,b),code))
            else:
                assert a<0
        # Every ordering occurs equally often.
        maxima.append((total*(120//len(orbit)),code))
    print(f'{p}/{q}: {len(maxima)} classes, {labeled} labeled graphs, '
          f'maximum integer coefficient and graph code {max(maxima)}')
    assert max(maxima)[0]<0
    if critical:
        ratio,code=max(critical_rows)
        print(f'Strict lower endpoint for these fixed factors: {ratio}, graph code {code}')
    return maxima


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--critical',action='store_true')
    parser.add_argument('files',nargs='+')
    args=parser.parse_args()
    for path in args.files:
        with open(path) as f:
            check(json.load(f),args.critical)
