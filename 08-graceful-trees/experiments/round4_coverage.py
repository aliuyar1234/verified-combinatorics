"""Test explicit alpha-path and spider bridge constructions for an internal zero."""
from collections import Counter
from functools import cache
from itertools import product
from round2_formulas import alpha_junction, alpha_start, complement, invert_bands
from round2_roots import cut, graceful_path, split_at_hub, witness, validate
from round2_formulas import ordinary_start, graft, zigzag
from round3_double_two_tip import middle_zero


@cache
def rows(n):
    paths = set()
    for d in range(n):
        if (d, n-1-d) != (2, 2):
            paths.add(alpha_junction(d, n-1-d))
    for r in range((n-1)//2 + 1):
        if not (r and n == 4*r+1):
            paths.add(alpha_start(n, r))
    result = set()
    for f in paths:
        t = cut(f)
        for g in [f, invert_bands(f, t)]:
            for h in [g, complement(g)]:
                result.update([h, h[::-1]])
    assert all(graceful_path(f) and cut(f) is not None for f in result)
    return tuple((cut(f), f) for f in result)


@cache
def exterior_core(a, m, c):
    candidates = ((max(t-f[a]+1, f[a]-t), t, f) for t, f in rows(a+m+c+1)
                  if f[a+m] == 0)
    return min(candidates, default=(10**9, 0, ()))


def bridge(t, f, u, length):
    x = f[u]
    start = length+x-t-1 if x <= t else x-t-1
    return graft(f, t, ordinary_start(length, start))


@cache
def path_values(a,b):
    return {f[a]: (f[a], *f[:a][::-1], *f[a+1:]) for t,f in rows(a+b+1)}


@cache
def tips(a,b,j):
    if not j:
        return path_values(a,b)
    q = a+b+1
    f = path_values(a,b)[0]
    for _ in range(j):
        f = tuple(len(f)-x for x in f)+(0,)
    result = {0: f, q+j-1: complement(f)}
    for t,f in rows(j):
        x = f[-1]
        need = q+x-t-1 if x <= t else x-t-1
        core = path_values(a,b).get(need)
        if core is not None:
            joined = graft(f,t,core)
            h = joined[j:]+joined[:j][::-1]
            result[h[-1]] = h
            result[q+j-1-h[-1]] = complement(h)
    return result


@cache
def split_options(m,c):
    return [(j, t, f) for j in range(m)
            for t,f in rows(m+c-j) if f[m-1-j] == 0]


@cache
def unit_core(a,b,m):
    k = (m+1)//2
    path = alpha_junction(a,b)
    spine = invert_bands(zigzag(m+2), k)
    h = tuple(k+x for x in (path[a], *path[:a][::-1], *path[a+1:]))
    h += tuple(x if x<=k else x+a+b for x in spine[1:])
    t = k+cut(path)
    if m%2:
        return len(h)-2-t, complement(h)
    return t,h


def find(a,b,m,c):
    if (a,b)==(2,2):
        return 'known', middle_zero(m,c)
    if c==1:
        return 'known', unit_core(a,b,m)[1]
    for retained,added in ((a,b),(b,a)):
        minimum,t,f = exterior_core(retained,m,c)
        if added >= minimum:
            joined = bridge(t,f,retained,added)
            retained_arm = joined[:retained][::-1]
            third_arm = joined[retained+1:len(f)]
            added_arm = joined[len(f):]
            arms = (retained_arm, added_arm) if retained==a else (added_arm,retained_arm)
            return 'exterior bridge', (joined[retained], *arms[0], *arms[1], *third_arm)
    t,f = unit_core(a,b,m)
    if c-1 >= len(f)-1-t:
        return 'middle extension', bridge(t,f,len(f)-1,c-1)
    for j,t,f in split_options(m,c):
        q = a+b+j+1
        x = f[0]
        need = q+x-t-1 if x<=t else x-t-1
        if 0 <= need < q:
            base = tips(a,b,j).get(need)
            if base is not None:
                joined = graft(f,t,base)
                return 'split', joined[len(f):]+joined[:len(f)]
    arms = (a,b,m+c)
    if (a,b,m,c)==(1,1,1,2):
        return 'obstruction', None
    h = witness(arms,2,m) if sum(arms)<=18 else split_at_hub(a,b,m,c)
    if h is None:
        h = witness(arms,2,m)
    return 'individual witness', h


if __name__ == '__main__':
    counts = Counter()
    for a in range(1,41):
        for b,m,c in product(range(a,41), range(1,41), range(1,41)):
            kind,f = find(a,b,m,c)
            if kind != 'obstruction':
                validate((a,b,m+c),a+b+m,f)
            counts[kind] += 1
    print('Tested 1 <= a <= b <= 40 and 1 <= m,c <= 40.')
    for kind,n in counts.items():
        print(f'{kind}: {n}')
    print(f'Verified {sum(counts.values())-counts["obstruction"]} complete labelings.')
