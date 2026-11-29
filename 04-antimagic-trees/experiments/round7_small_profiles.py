"""Check full modular block assignments on the normalized small-order profiles."""
from functools import lru_cache
from itertools import combinations, permutations
from round6_abstract_profiles import capacity, profiles


def configurations(q):
    for key in profiles():
        if max(w for _, w in key) < 3:
            continue
        base = capacity(key, ())
        unused = q - 1 - sum(w for _, _, w in base)
        for t in range(unused // 3 + 1):
            remaining = unused - 3*t
            if remaining % 2 == 0:
                p = remaining//2
                yield key, p, t, base + ((-1, (), 2),)*p + ((-1, (), 3),)*t


def full_assignment(q, rows, two_swaps_only=False):
    labels = tuple(range(1,q))
    for swap in permutations(range(4)):
        if any(swap[i] == i for i in range(4)):
            continue
        if two_swaps_only and any(swap[swap[i]] != i for i in range(4)):
            continue
        if any(o >= 0 and swap[o] in pins for o, pins, _ in rows):
            continue
        for val in permutations(labels, 4):
            if val[0] > q//2:
                continue
            out = tuple((val[swap[i]]-val[i])%q for i in range(4))
            if len(set(out)) != 4:
                continue
            fixed = []
            for o, pins, width in rows:
                block = tuple(val[i] for i in pins)
                if o >= 0:
                    if block and block != (out[o],):
                        break
                    block = (out[o],)
                elif len(block) == width and sum(block)%q:
                    break
                fixed.append(block)
            else:
                used = tuple(x for block in fixed for x in block)
                if len(set(used)) != len(used):
                    continue
                order = sorted((i for i,(o,p,_) in enumerate(rows) if o<0 and p),
                               key=lambda i: rows[i][2]-len(fixed[i]))
                pairs = [i for i,(o,p,w) in enumerate(rows) if o<0 and not p and w==2]
                triples = [i for i,(o,p,w) in enumerate(rows) if o<0 and not p and w==3]
                mask=sum(1<<x for x in labels if x not in used)

                def members(pool):
                    while pool:
                        bit=pool & -pool
                        yield bit.bit_length()-1
                        pool-=bit

                @lru_cache(None)
                def remaining(pool,nt):
                    singles=[x for x in members(pool) if not (pool>>(q-x))&1]
                    if len(singles)>3*nt:return None
                    if nt==0:
                        return (),tuple((x,q-x) for x in members(pool) if x<q-x)
                    if not singles and nt%2==0:
                        from generate_three_sibling_supply import packing
                        pack=packing(q,{x for x in members(pool) if x<q-x},nt//2)
                        if pack is not None:
                            ts=[]
                            for a,b,c in pack:
                                row=(a,b,q-c if a+b==c else c)
                                ts.extend((row,tuple(q-x for x in row)))
                                for x in row:pool ^= (1<<x)|(1<<(q-x))
                            return tuple(ts),tuple((x,q-x) for x in members(pool) if x<q-x)
                    starts=singles[:1] or tuple(members(pool))
                    for x in starts:
                        for y in members(pool ^ (1<<x)):
                            z=(-x-y)%q
                            if z<=y or z==x or not pool>>z & 1:continue
                            result=remaining(pool ^ ((1<<x)|(1<<y)|(1<<z)),nt-1)
                            if result is not None:
                                ts,ps=result
                                return ((x,y,z),)+ts,ps

                def fill(i,pool):
                    if i==len(order):
                        result=remaining(pool,len(triples))
                        if result is None:return False
                        ts,ps=result
                        for j,row in zip(triples,ts,strict=True):fixed[j]=row
                        for j,row in zip(pairs,ps,strict=True):fixed[j]=row
                        return True
                    j=order[i]
                    rem=rows[j][2]-len(fixed[j])
                    if rem==0:return fill(i+1,pool)
                    for prefix in combinations(members(pool),rem-1):
                        last=(-sum(fixed[j])-sum(prefix))%q
                        if (prefix and last<=prefix[-1]) or not pool>>last & 1:continue
                        tail=prefix+(last,)
                        if fill(i+1,pool ^ sum(1<<x for x in tail)):
                            fixed[j]+=tail
                            return True
                    return False

                if fill(0,mask):
                    assert sorted(x for b in fixed for x in b)==list(labels)
                    return val,swap,fixed
    return None


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument('orders', nargs='+', type=int)
    parser.add_argument('--two-swaps', action='store_true')
    args = parser.parse_args()
    for q in args.orders:
        failures = []
        count = 0
        for key,p,t,rows in configurations(q):
            count += 1
            if full_assignment(q, rows, args.two_swaps) is None:
                failures.append((key,p,t))
        print(q, count, 'configurations;', len(failures), 'without a block assignment', flush=True)
        for x in failures:
            print(x,flush=True)
