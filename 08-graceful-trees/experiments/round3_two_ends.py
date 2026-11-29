"""Construct a graceful double hub with two two-edge arms at each end and zero on its bridge."""
from functools import cache
from round3_double_two_tip import (
    SEEDS, alpha_check, near_tip, ordinary_small_tip, small_tip, tip_one, validate,
)
from round2_formulas import alpha_start, complement, graft, invert_bands, zigzag
from round2_roots import edges_of
from pendant_census import check, rooted_labeling


@cache
def midpoint_path(p):
    if p>=20:
        inner=midpoint_path(p-10)
        return graft(invert_bands(zigzag(10),4),4,inner)
    assert 10<=p<20
    def visit(x,unused,weights):
        if not unused:
            return (x,p//2) if weights == 1<<abs(x-p//2) else None
        free=unused | 1<<x | 1<<(p//2)
        if not ((free>>(weights.bit_length()-1)) & free):
            return None
        for y in sorted(range(p),key=lambda v:-abs(x-v)):
            w=1<<abs(x-y)
            if unused & (1<<y) and weights & w:
                tail=visit(y,unused^(1<<y),weights^w)
                if tail is not None:
                    return (x,)+tail
    result=visit(4,sum(1<<i for i in range(p) if i not in (4,p//2)),(1<<p)-2)
    assert result is not None
    return result


def midpoint(k):
    p=k-6
    path=complement(midpoint_path(p))
    labels=graft(SEEDS[6],5,path)
    if labels[-1]!=(k+4)//2:
        labels=complement(labels)
    assert labels[-1]==(k+4)//2
    return labels


def small_alpha_tip(k,s):
    if s==1:
        return tip_one(k)
    n=k+5
    for size in (2*s+4,2*s+3):
        base_k=size-5
        p=n-size
        if base_k<3 or p<2*s+1 or p==4*s+1:
            continue
        t=(size-1)//2
        base=invert_bands(tip_one(base_k),t)
        assert base[-1]==s
        f=alpha_start(p,s)
        if p%2:
            base=complement(base)
        h=graft(f,(p-1)//2,base)
        answer=h[p:]+h[:p][::-1]
        assert answer[-1]==s
        alpha_check(k,answer,(k+4)//2)
        return answer
    raise ValueError((k,s))


def any_tip(k,r):
    top=k+4
    if 2*r>top:
        base=any_tip(k,top-r)
        return complement(base) if base else None
    if k<30:
        # Small orders may use the same arithmetic reductions; exact search is
        # needed only when their parameters overlap.
        if k>=16 and r==top//2:
            return midpoint(k)
        if k<=12:
            return small_tip(k,r)
    if 3*r+2<=k+5:
        return ordinary_small_tip(k,r)
    if r==top//2 and k>=16:
        return midpoint(k)
    s=top//2-r
    if s>0 and (s==1 or k+5>=4*s+7):
        return invert_bands(small_alpha_tip(k,s),top//2)
    return exact_tip(k,r)


@cache
def exact_tip(k,r):
    edges=edges_of((2,2,k))
    f=rooted_labeling(edges,4+k if k else 0,root_value=r)
    return tuple(f[i] for i in range(k+5)) if f else None


def two_ends(m1,m2):
    # Return the two label vectors and their connecting edge, or a single
    # direct finite witness for the cases in which the stump uses the bridge.
    assert 1<=m1<=m2
    s,t,f=near_tip(m1)
    k=m2-s-1
    if k>=0:
        size=k+5
        x=f[-1]
        r=size+x-t-1 if x<=t else x-t-1
        if 0<=r<size:
            g=any_tip(k,r)
            if g:
                h=graft(f,t,g)
                a=edges_of((2,2,m1+s)); b=edges_of((2,2,k))
                edges=a+[(len(f)+u,len(f)+v) for u,v in b]+[(len(f)-1,len(f)+(len(g)-1 if k else 0))]
                check(dict(enumerate(h)),edges,len(h))
                assert h[4+m1]==0
                return h,edges
    assert m2<=4
    n=m1+m2+9
    edges=edges_of((2,2,m1+m2))
    other=4+m1+m2
    edges.extend([(other,other+1),(other+1,other+2),(other,other+3),(other+3,other+4)])
    f=rooted_labeling(edges,4+m1)
    h=tuple(f[i] for i in range(n))
    check(dict(enumerate(h)),edges,n)
    return h,edges


if __name__=='__main__':
    for k in range(61):
        for r in range(k+5):
            f=any_tip(k,r)
            if f is None:
                assert k==0 and r==2
                continue
            validate(k,f)
            assert f[-1 if k else 0]==r
    for m1 in range(1,51):
        for m2 in range(m1,51):
            two_ends(m1,m2)
    print('Every possible long-tip label checked for 0 <= k <= 60, except the impossible center 2 at k=0.')
    print('All 1,275 sorted positive bridge splits through length 50 on each side checked with middle zero.')
