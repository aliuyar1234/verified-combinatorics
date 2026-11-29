"""Check only sufficient inequalities from the new unbounded constructions."""
from itertools import permutations, product


def regular(n, r):
    return r == 0 or n != 4*r+1


def junction_value(a,b,r):
    for x,y in ((a,b),(b,a)):
        for value in (r,a+b-r):
            if value < 0:
                continue
            if x//2+3*value<y:
                return True
            if value<=x//2<y and regular(x+1,value):
                return True
            if y>=2:
                cut=x//2+1+(y-2-(y-1)//2)
                s=cut-value
                if (0<=s<=x//2 and regular(x+1,s) and
                        x//2-s<=(y-1)//2 and regular(y,x//2-s)):
                    return True
    return False


def covered(a,b,m,c):
    if (a,b)==(2,2) or c==1 or (a,b,m,c)==(1,1,1,2):
        return True
    if c >= (m+a+b)//2+3:
        return True
    for x,y in ((a,b),(b,a)):
        n=x+m
        if (n,c)!=(2,2) and (n+c)//2<y:
            return True
        if n>=2 and c//2<=(n-1)//2<y and regular(n,c//2):
            return True
    d=m-1
    r=c//2
    if (c>=2 and d//2<=(c-1)//2 and regular(c,d//2) and
            junction_value(a,b,r if d%2==0 else c-r)):
        return True
    for j in range(m):
        p=m-1-j
        if p and (p<2*r+1 or not regular(p,r)):
            continue
        if a+b+j==r or j==0 and junction_value(a,b,r):
            return True
        for x,y in ((a,b),(b,a)):
            if r==(x+j)//2 and j//2<y:
                return True
            if r<=(x+j)//2<y and regular(x+j+1,r):
                return True
    return False


if __name__=='__main__':
    # Prescribing an arbitrary value at the junction of a path is a stronger
    # assertion than prescribing zero. Test the smallest odd central example
    # with (a,b) different from both (1,1) and (2,2).
    hits = 0
    for order in permutations((0,1,2,4,5,6)):
        labels = (*order[:3], 3, *order[3:])
        hits += len({abs(x-y) for x,y in zip(labels,labels[1:])}) == 6
    assert hits == 0
    print('Seven-vertex path, center fixed to 3: zero graceful labelings in 720 permutations.')
    gaps=[(a,b,m,c) for a in range(1,41)
          for b,m,c in product(range(a,41),range(1,41),range(1,41))
          if not covered(a,b,m,c)]
    print('Uncovered by sufficient inequalities:', len(gaps))
    print('First ten:', gaps[:10])
    print('Last ten:', gaps[-10:])
    for k in [5,10,20,40,80,160,320,1024]:
        assert covered(k,k,4*k,2*k)
        assert not covered(2*k,2*k,2*k+1,2*k)
    print('The cut-start construction covers (k,k,4k,2k) at eight tested scales.')
    print('The inequalities miss (2k,2k,2k+1,2k) at the same eight scales.')
