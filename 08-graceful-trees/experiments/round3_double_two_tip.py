"""Internal zero on (2,2,m+c), at distance m from the hub."""
from functools import cache

from pendant_census import check, rooted_labeling
from round2_formulas import alpha_start, complement, graft, invert_bands, ordinary_start, zigzag
from round2_roots import edges_of


def validate(k, labels):
    check(dict(enumerate(labels)), edges_of((2, 2, k)), k+5)


def alpha_check(k, labels, cut):
    validate(k, labels)
    assert all((labels[u] <= cut) != (labels[v] <= cut) for u,v in edges_of((2,2,k)))


SEEDS = {
    3: (5,2,6,3,4,0,7,1),
    4: (3,6,2,5,4,8,0,7,1),
    5: (9,0,8,2,7,3,6,4,5,1),
    6: (4,7,3,6,5,9,0,10,2,8,1),
}

SHORT = {
    1: (2,3,(5,2,6,3,4,0,7,1)),
    2: (1,3,(2,5,1,4,3,7,0,6)),
    3: (1,3,(5,2,7,3,4,1,8,0,6)),
    4: (1,4,(4,7,2,5,3,8,1,9,0,6)),
}


def tip_one(k):
    labels = SEEDS[3 + (k-3)%4]
    while len(labels) < k+5:
        prefix = invert_bands(zigzag(4), 1)
        joined = graft(prefix, 1, labels)
        labels = joined[4:] + joined[:4][::-1]
    assert labels[-1] == 1
    alpha_check(k, labels, (k+4)//2)
    return labels


def near_tip(m):
    if m < 5:
        s,cut,labels = SHORT[m]
    else:
        k=m-2
        base=tip_one(k)
        joined=graft((1,0,2),0,base)
        labels=joined[3:]+joined[:3][::-1]
        s,cut=1,1+(k+4)//2
    assert labels[4+m]==0
    alpha_check(m+s,labels,cut)
    return s,cut,labels


def tip_zero(k):
    labels=(0,4,1,2,3)
    for _ in range(k):
        labels=tuple(len(labels)-x for x in labels)+(0,)
    return labels


@cache
def small_tip(k,r):
    assert 0<=k<=12
    tip=4+k if k else 0
    f=rooted_labeling(edges_of((2,2,k)),tip,root_value=r)
    return tuple(f[i] for i in range(k+5)) if f else None


def ordinary_small_tip(k,r):
    n=k+5
    if k<=12:
        return small_tip(k,r)
    if r==0:
        return tip_zero(k)
    if r==1:
        return tip_one(k)
    if r in (2,3):
        size=6 if n-6 != 4*r+1 else 7
        base=small_tip(size-5,r)
    else:
        size=r+1 if n-(r+1)!=4*r+1 else r+2
        h=size-5
        if size==r+1:
            base=complement(tip_zero(h))
        else:
            base=complement(tip_one(h) if h>=3 else small_tip(h,1))
    p=n-size
    f=alpha_start(p,r)
    t=(p-1)//2
    required=size+f[-1]-t-1 if f[-1]<=t else f[-1]-t-1
    tip=size-1 if size>5 else 0
    assert base is not None and base[tip]==r
    if required!=r:
        base=complement(base)
    assert base[tip]==required
    joined=graft(f,t,base)
    answer=joined[p:]+joined[:p][::-1]
    validate(k,answer)
    assert answer[-1]==r
    return answer


def middle_zero(m,c):
    assert m>=1 and c>=1
    s,cut,f=near_tip(m)
    if c==s:
        return f
    extra=c-s
    tip=f[-1]
    start=extra+tip-cut-1 if tip<=cut else tip-cut-1
    if extra>0 and 0<=start<extra:
        return graft(f,cut,ordinary_start(extra,start))
    # The outer path starts at the junction, giving zero at the bridge.
    r=c//2
    base=ordinary_small_tip(m-1,r)
    if base is None:
        # The five-vertex path's center cannot carry label two.
        assert (m,c) in ((1,4),(1,5))
        edges=edges_of((2,2,m+c))
        witness=rooted_labeling(edges,4+m)
        return tuple(witness[i] for i in range(m+c+5))
    outer=graft(zigzag(c+1),r,complement(base))
    return outer[c+1:]+outer[:c+1]


if __name__=='__main__':
    for m in range(1,101):
        for c in range(1,101):
            result=middle_zero(m,c)
            validate(m+c,result)
            assert result[4+m]==0
    print('All 10,000 internal-root (2,2,m+c) cases for 1 <= m,c <= 100 passed.')
    for m,c in [(1001,4),(1001,408),(1001,999),(4,1001),(398,199),(250,100)]:
        result=middle_zero(m,c)
        validate(m+c,result)
        assert result[4+m]==0
    print('Six additional unbounded-constructor checks passed.')
