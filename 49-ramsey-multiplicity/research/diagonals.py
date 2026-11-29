"""Exact partition recurrence for balanced blow-ups and verification on literal tuples."""
import itertools
import math
import sys
import zipfile
from fractions import Fraction as Q


def partitions(n):
    if n == 0:
        yield ()
        return
    for part in partitions(n-1):
        yield (*part,1)
        for i in range(len(part)):
            yield (*part[:i],part[i]+1,*part[i+1:])


def graph6(data):
    digits = [x-63 for x in data.strip()]
    if digits[0] == 63:
        n, digits = digits[1]*4096+digits[2]*64+digits[3], digits[4:]
    else:
        n, digits = digits[0], digits[1:]
    bits = (bool(x >> j & 1) for x in digits for j in reversed(range(6)))
    rows = [0]*n
    for b in range(n):
        for a in range(b):
            if next(bits):
                rows[a] |= 1<<b
                rows[b] |= 1<<a
    return rows


def pinned(rows,t):
    def visit(mask,k):
        if k == 1:
            return mask.bit_count()
        total = 0
        while mask:
            bit = mask & -mask
            mask -= bit
            total += visit(mask & rows[bit.bit_length()-1], k-1)
        return total
    # Ordered embeddings, with the first vertex fixed at zero.
    return [0,1]+[math.factorial(k-1)*visit(rows[0],k-1) for k in range(2,t+1)]


def density(counts,n,k,inner,recursive=False):
    total = 0
    for p in partitions(k):
        if recursive and len(p)==1:
            continue
        total += counts[len(p)]*math.prod(inner[s] for s in p)
    return Q(total,n**(k-1)-int(recursive))


def evaluate(rows,t):
    n=len(rows)
    graphs=[rows,[(1<<n)-1 ^ (1<<i) ^ r for i,r in enumerate(rows)]]
    counts=[pinned(g,t) for g in graphs]
    def diagonal(p):
        return sum(density(c,n,t,[z**math.comb(k,2) for k in range(t+1)])
                   for c,z in zip(counts,(p,1-p)))
    rec=[]
    for c in counts:
        h=[1,1]
        for k in range(2,t+1):
            h.append(density(c,n,k,h,True))
        rec.append(h[t])
    # Bernstein coefficients of the total density minus its p=0 endpoint.
    # p^k has coefficient C(j,k)/C(E,k) at j in the degree-E basis.
    E=math.comb(t,2)
    bern=[sum(Q(c[len(part)]*math.comb(i,k),n**(t-1)*math.comb(E,k))
              for c,i in zip(counts,(j,E-j)) for part in partitions(t)
              for k in [sum(math.comb(s,2) for s in part)])
          -diagonal(Q(0)) for j in range(E+1)]
    return diagonal, sum(rec), bern


def nested(outer,inner,t,inner_red=Q(0)):
    """Two independent balanced labels per vertex, with a coin at the last tie."""
    result=Q(0)
    for red in (True,False):
        def color(rows):
            return rows if red else [(1<<len(rows))-1 ^ (1<<i) ^ r for i,r in enumerate(rows)]
        inc=pinned(color(inner),t)
        coin=inner_red if red else 1-inner_red
        profile=[1]+[density(inc,len(inner),k,[coin**math.comb(j,2) for j in range(k+1)])
                     for k in range(1,t+1)]
        result+=density(pinned(color(outer),t),len(outer),t,profile)
    return result


def tests():
    rows=[0b1010,0b0101,0b1010,0b0101]
    for t in (4,5):
        diagonal, iteration, _ = evaluate(rows,t)
        for p in (Q(0),Q(1,3),Q(1)):
            actual=Q(0)
            for ids in itertools.product(range(4),repeat=t):
                red=[p if i==j else Q(rows[i]>>j & 1) for i,j in itertools.combinations(ids,2)]
                actual+=math.prod(red)+math.prod(1-r for r in red)
            assert diagonal(p)==actual/4**t
        k2=[2,1]
        # Replacing each outer part by a two-vertex template with a blue diagonal.
        grid=[(a,b) for a in range(4) for b in range(2)]
        product_rows=[sum(1<<j for j,(c,d) in enumerate(grid)
                          if (rows[a]>>c&1 if a!=c else k2[b]>>d&1)) for a,b in grid]
        assert nested(rows,k2,t)==evaluate(product_rows,t)[0](Q(0))
        # One-step reinsertion for the four-part cycle via exhaustive sums
        # over all top-level labels (independent of the partition enumeration).
        for g in (rows,[15 ^ (1<<i) ^ x for i,x in enumerate(rows)]):
            h=[1,1]
            for k in range(2,t+1):
                s=Q(0)
                for ids in itertools.product(range(4),repeat=k):
                    support=set(ids)
                    if len(support)>1 and all(g[i]>>j&1 for i,j in itertools.combinations(support,2)):
                        s+=math.prod(h[ids.count(v)] for v in support)
                h.append(s/(4**k-4))
            if g is rows: a=h[t]
            else: assert a+h[t]==iteration


if __name__=='__main__':
    tests()
    with zipfile.ZipFile(sys.argv[1]) as archive:
        for t,base in [(4,Q(4551721,150994944)),(5,Q(2320651,1358954496))]:
            rows=graph6(archive.read(f'graphs/c{t}.graph6.txt'))
            f,iteration,bern=evaluate(rows,t)
            assert f(Q(0))==base
            print(t,len(rows),'simple',base,'half',f(Q(1,2)),'iterated',iteration,
                  'Bernstein differences',*[str(b) for b in bern])
        for t in (4,5):
            outer=graph6(archive.read(f'graphs/c{t}.graph6.txt'))
            inner=graph6(archive.read('graphs/c5.graph6.txt'))
            print(t,'inside PPSS192',nested(outer,inner,t))
