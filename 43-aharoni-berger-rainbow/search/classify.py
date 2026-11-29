"""Classify (n,n) rainbow-free families for n=2,3, discarding isolated vertices."""
from collections import Counter
from itertools import permutations, product


def endpoint_patterns(n, prefix=()):
    """Restricted-growth strings enumerate equality partitions, once each."""
    if len(prefix) == n * n:
        yield prefix
        return
    row_start = (len(prefix) // n) * n
    for name in range(max(prefix, default=-1) + 2):
        if name not in prefix[row_start:]:
            yield from endpoint_patterns(n, prefix + (name,))


def choice_mask(pattern, n):
    """Bit j is set when tuple j has distinct endpoints on this side."""
    mask = 0
    for j, choice in enumerate(product(range(n), repeat=n)):
        if len({pattern[n * c + i] for c, i in enumerate(choice)}) == n:
            mask |= 1 << j
    return mask


def rename(pattern):
    names = {}
    return tuple(names.setdefault(x, len(names)) for x in pattern)


def permutations_of_edges(n):
    perms = tuple(permutations(range(n)))
    for order in perms:
        for slots in product(perms, repeat=n):
            yield tuple(n * c + i for c in order for i in slots[c])


def orbit(pair, reorderings):
    left, right = pair
    return {
        (rename(left[k] for k in order), rename(right[k] for k in order))
        for order in reorderings
    }


def classify(n):
    pats = [(p, choice_mask(p, n)) for p in endpoint_patterns(n)]
    bad = {(a, b) for a, m in pats for b, k in pats if m & k == 0}
    print(f'n={n}: {len(pats)} patterns per side; {len(pats)**2} pairs; {len(bad)} rainbow-free')
    reorderings = tuple(permutations_of_edges(n))
    while bad:
        representative = min(bad)
        members = orbit(representative, reorderings)
        assert members <= bad
        bad -= members
        a, b = representative
        print(f'  left={a} right={b} orbit={len(members)} '
              f'side-swap-in-orbit={(b, a) in members} '
              f'edge multiplicities={sorted(Counter(zip(a, b)).values())}')


if __name__ == '__main__':
    for size in [2, 3]:
        classify(size)
