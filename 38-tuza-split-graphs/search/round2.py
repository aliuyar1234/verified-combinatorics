"""Compare explicit constructions. Each reported bound uses independently checked witnesses."""
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
import json
import random

from construction import construct, decompose, verify


def capped(groups):
    # Keep the first c copies. A cover using spokes at all c copies can buy
    # every base for the same price. A spoke-free copy already covers its twins.
    counts = Counter()
    keep = []
    for x, group in enumerate(groups):
        key = tuple(group)
        if counts[key] < comb(len(group), 2):
            keep.append(x)
            counts[key] += 1
    return keep


def lift(k, groups, keep, pack, cover):
    copies = {}
    for x, group in enumerate(groups):
        copies.setdefault(tuple(group), []).append(x)
    result = {(a, b if b < k else k + keep[b-k]) for a, b in cover}
    for group, xs in copies.items():
        if len(xs) <= comb(len(group), 2):
            continue
        bases = set(combinations(group, 2))
        if bases <= result:
            continue
        spokes = {(a, k+x) for a in group for x in xs} & result
        assert len(spokes) >= len(bases)
        result.difference_update(spokes)
        result.update(bases)
    assert len(result) <= len(cover)
    return [(a,b,c if c < k else k+keep[c-k]) for a,b,c in pack], result


def multi(k, groups, cut=None):
    edges = set(combinations(range(k), 2))
    pack = []
    for x in sorted(range(len(groups)), key=lambda x: (len(groups[x]), x)):
        free = set(groups[x])
        for a,b in combinations(groups[x], 2):
            if a in free and b in free and (a,b) in edges:
                if cut is not None and ((cut >> a) ^ (cut >> b)) & 1 == 0:
                    continue
                pack.append((a,b,k+x))
                edges.remove((a,b))
                free.difference_update((a,b))
    return pack + decompose(list(range(k)), edges)


def trial(k, groups):
    oldp, oldc = construct(k, groups)
    verify(k, groups, oldp, oldc)
    cols = [(len(oldc), len(oldp))]
    allbase = set(combinations(range(k), 2))
    p = multi(k, groups)
    c = min((oldc, allbase), key=len)
    verify(k, groups, p, c)
    cols.append((len(c), len(p)))
    keep = capped(groups)
    trimmed = [groups[x] for x in keep]
    pp, cc = construct(k, trimmed)
    pp, cc = lift(k, groups, keep, pp, cc)
    verify(k, groups, pp, cc)
    cols.append((len(cc), len(pp)))
    # Four deterministic balanced cuts, plus the cut across alternating labels.
    rng = random.Random(137)
    masks = [sum(1 << a for a in range(0,k,2))]
    masks.extend(sum(1 << a for a in rng.sample(range(k), k//2)) for _ in range(4))
    crossing = max((multi(k, groups, z) for z in masks), key=len)
    verify(k, groups, crossing, c)
    cols.append((len(c), len(crossing)))
    return cols


def main():
    rng = random.Random(20261129)
    rows = [json.loads(line) for line in Path(__file__).with_name('round1.jsonl').read_text().splitlines()]
    for k in range(8,17):
        for i in range(60):
            pool = list(range(k))
            popular = rng.sample(pool, rng.randint(4,k-1))
            groups = []
            for _ in range(rng.randint(1,2*k)):
                domain = popular if i % 3 and rng.random() < .8 else pool
                groups.append(sorted(rng.sample(domain,rng.randint(4,min(k-1,len(domain))))))
            rows.append(dict(k=k,groups=groups))
    for i,row in enumerate(rows,1):
        cols = trial(row['k'], row['groups'])
        print(json.dumps(dict(row=i,k=row['k'],bounds=cols,
                              slack=2*max(p for c,p in cols)-min(c for c,p in cols))),flush=True)


if __name__ == '__main__':
    main()
