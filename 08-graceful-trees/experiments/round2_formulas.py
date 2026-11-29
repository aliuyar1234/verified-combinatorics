"""Arithmetic path and hub-zero spider constructions, with independent finite checks."""
from itertools import combinations_with_replacement, product

from pendant_census import check
from round2_roots import cut, edges_of, equal_arms, graceful_path, validate


def zigzag(n):
    return tuple(i//2 if i%2 == 0 else n-1-i//2 for i in range(n))


def complement(f):
    return tuple(len(f)-1-x for x in f)


def invert_bands(f, t):
    return tuple(t-x if x <= t else len(f)+t-x for x in f)


def graft(f, t, g):
    return tuple(x if x <= t else x+len(g) for x in f) + tuple(t+1+x for x in g)


def odd_block(n, r, g):
    # The reversed first 2r+1 zigzag vertices start at r and end at zero.
    block = tuple(i//2 if i%2 == 0 else n-1-i//2 for i in reversed(range(2*r+1)))
    return block + tuple(r+1+x for x in complement(g))


def alpha_start(n, r):
    """Start in the low class at r. Odd order 4r+1 has the midpoint exception."""
    t = (n-1)//2
    if not 0 <= r <= t or (r and n == 4*r+1):
        raise ValueError((n, r))
    frames = []
    while r:
        if 2*r > t:
            frames.append(('invert', n, t))
            r = t-r
        elif n == 4*r+2 or n == 6*r+3:
            frames.append(('odd', n, r))
            n -= 2*r+1
        else:
            frames.append(('even', n, r))
            n -= 2*r+2
        t = (n-1)//2
    f = zigzag(n)
    for op, n, r in reversed(frames):
        if op == 'invert':
            f = invert_bands(f, r)
        elif op == 'odd':
            f = odd_block(n, r, f)
        else:
            f = graft(invert_bands(zigzag(2*r+2), r), r, f)
    return f


def ordinary_start(n, r):
    if r > (n-1)//2:
        return complement(ordinary_start(n, n-1-r))
    if r and n == 4*r+1:
        return odd_block(n, r, complement(alpha_start(2*r, r-1)))
    return alpha_start(n, r)


def alpha_junction(d, e):
    if d > e:
        return alpha_junction(e, d)[::-1]
    if d == 0:
        return zigzag(e+1)
    if d == 1:
        return complement(zigzag(e+2))
    if (d,e) == (2,2):
        raise ValueError((d,e))
    if (d,e) == (6,6):
        return (4,10,3,11,1,12,0,9,5,8,6,7,2)
    if (d,e) == (3,5):
        return (7,2,6,0,8,1,4,3,5)
    r = d//2
    if d == e and d%2 == 0:
        # End the prefix with zero followed by its second-largest label.
        f = complement(odd_block(d+2, 1, alpha_start(d-1, 1))[::-1])
        return graft(f, r, alpha_start(e-1, r-1))
    if e == 4*r+1:
        # A different prefix avoids an exceptional endpoint of the suffix.
        f = complement(zigzag(d+2)[::-1])
        return graft(f, r, alpha_start(e-1, d-r))
    return graft(zigzag(d+1)[::-1], r, complement(alpha_start(e, r)))


def spider_hub(a, b, c):
    if not 1 <= a <= b <= c:
        raise ValueError((a,b,c))
    if a == c:
        return equal_arms(a)
    if a == b == 2:
        small = {
            3: (0,7,1,5,4,2,6,3),
            4: (0,8,1,6,2,5,7,4,3),
            5: (0,9,1,7,2,6,3,5,4,8),
            6: (0,10,1,8,2,7,5,9,4,3,6),
            7: (0,11,1,9,2,8,4,10,5,3,6,7),
            8: (0,12,1,10,2,9,4,11,5,8,6,7,3),
        }
        if c in small:
            return small[c]
        return graft(small[5], 4, ordinary_start(c-5, 3))
    f = alpha_junction(a,b)
    t = cut(f)
    reordered = (f[a], *f[:a][::-1], *f[a+1:])
    return graft(reordered, t, ordinary_start(c, c-t-1))


def spider_labels(arms):
    """Return a label for every vertex of a spider with up to five positive arms."""
    if len(arms) > 5 or any(a < 1 for a in arms):
        raise ValueError(arms)
    order = sorted(range(len(arms)), key=lambda i: arms[i])
    lengths = [arms[i] for i in order]
    if len(arms) <= 2:
        a = lengths[0] if lengths else 0
        path = zigzag(sum(lengths)+1)
        labels = (path[a], *path[:a][::-1], *path[a+1:])
    elif len(arms) == 3:
        labels = spider_hub(*lengths)
    elif len(arms) == 4:
        labels = spider_hub(*lengths[:3])
        for _ in range(lengths[3]):
            labels = tuple(len(labels)-x for x in labels)+(0,)
    elif lengths == [2]*5:
        # Four equal arms admit the band labeling with hub zero.
        labels = (0, 2,7, 4,5, 6,3, 8,1)
        for _ in range(2):
            labels = tuple(len(labels)-x for x in labels)+(0,)
    else:
        # Choose an exterior pair other than (2,2), retaining sorted core arms.
        j = next(i for i,x in enumerate(lengths) if x != 2)
        i = next(i for i in range(5) if i != j)
        order = [order[k] for k in range(5) if k not in (i,j)] + [order[i],order[j]]
        lengths = [arms[k] for k in order]
        a,b,c,d,e = lengths
        core = spider_hub(a,b,c)
        f = alpha_junction(d,e)
        t = cut(f)
        g = invert_bands(f,t)
        shifted = tuple(x if x <= t else x+a+b+c for x in g)
        labels = tuple(t+x for x in core) + shifted[:d][::-1] + shifted[d+1:]
    endpoint = 1
    result = [()] * len(arms)
    for i, length in zip(order, lengths):
        result[i] = labels[endpoint:endpoint+length]
        endpoint += length
    return (labels[0], *sum(result, ()))


def main():
    for n in range(1, 151):
        for r in range(n):
            f = ordinary_start(n, r)
            assert f[0] == r and graceful_path(f)
            if r <= (n-1)//2 and not (r and n == 4*r+1):
                assert cut(f) == (n-1)//2
    for d,e in product(range(101), repeat=2):
        if (d,e) != (2,2):
            f = alpha_junction(d,e)
            assert f[d] == 0 and cut(f) is not None and graceful_path(f)
    for arms in combinations_with_replacement(range(1, 51), 3):
        validate(arms, 0, spider_hub(*arms))
    total = 0
    for count in range(6):
        for arms in combinations_with_replacement(range(1, 21), count):
            labels = spider_labels(arms)
            check(dict(enumerate(labels)), edges_of(arms), sum(arms)+1)
            total += 1
    for arms in [(7, 2, 1, 8, 2), (2, 10000, 25, 19, 3)]:
        check(dict(enumerate(spider_labels(arms))), edges_of(arms), sum(arms)+1)
    print(f'All {total} sorted arm vectors with zero to five arms of lengths 1..20 verified.')
    print('All 11325 prescribed path endpoints through 150 vertices verified.')
    print('All 10200 allowed prescribed-zero paths for distances 0..100 verified.')
    print('All 22100 sorted hub-zero spiders for arm lengths 1..50 verified.')


if __name__ == '__main__':
    main()
