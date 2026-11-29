"""Independent small-graph oracle and stress checks for the constructive theorem."""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from random import Random

from construction import construct, verify
from hunt import evaluate


def exhaustive_numbers(k, groups):
    triangles = list(combinations(range(k), 3))
    for x, group in enumerate(groups, k):
        triangles.extend((*e, x) for e in combinations(group, 2))
    edges = sorted({e for t in triangles for e in combinations(t, 2)})
    masks = [sum(1 << edges.index(e) for e in combinations(t, 2)) for t in triangles]

    @lru_cache(None)
    def pack(i, used):
        if i == len(masks):
            return 0
        skip = pack(i+1, used)
        if used & masks[i]:
            return skip
        return max(skip, 1+pack(i+1, used | masks[i]))

    @lru_cache(None)
    def cover(remaining):
        if not remaining:
            return 0
        return 1 + min(cover(tuple(t for t in remaining if not t & (1 << i)))
                       for i in range(len(edges)) if remaining[0] & (1 << i))

    return pack(0, 0), cover(tuple(masks))


def check(k, groups):
    p, c = construct(k, groups)
    verify(k, groups, p, c)
    assert len(c) <= 2*len(p)


def main():
    types = [s for d in (2, 3) for s in combinations(range(4), d)]
    exact = 0
    for size in range(3):
        for groups in combinations_with_replacement(types, size):
            nu, tau = exhaustive_numbers(4, groups)
            row = evaluate(4, groups, 0)
            assert row['nu'] == [nu]*2 and row['tau'] == [tau]*2
            exact += 1
    for mask in range(1 << len(types)):
        check(4, [t for i,t in enumerate(types) if mask >> i & 1])

    rng = Random(1981)
    sizes = [5, 8, 11, 16, 17, 32, 64]
    for k in sizes:
        for _ in range(15):
            groups = [tuple(sorted(rng.sample(range(k), rng.choice((2,3)))))
                      for _ in range(rng.randrange(3*k))]
            check(k, groups)
    print(f'{exact} exact oracle comparisons and {2**len(types)+15*len(sizes)} checked degree-three certificates')


if __name__ == '__main__':
    main()
