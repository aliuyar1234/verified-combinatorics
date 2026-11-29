"""Compress the entire independent side to at most one center per clique base."""
from itertools import combinations, combinations_with_replacement

from check import exhaustive_numbers
from construction import matching_and_cover


def compress(groups):
    choices = [list(combinations(s, 2)) for s in groups]
    matched, paid, bases = matching_and_cover(choices)
    reps = {e: x for x,e in matched.items() if e in bases}
    assert set(reps) == bases and set(paid).isdisjoint(reps.values())
    assert all(x in paid or set(row) <= bases for x,row in enumerate(choices))
    assert set(paid) | set(reps.values()) == set(matched)
    return [groups[x] for x in paid] + sorted(bases), sorted(matched)


if __name__ == '__main__':
    count = 0
    shortened = 0
    for k in (3,4):
        types = [s for d in range(2,k+1) for s in combinations(range(k), d)]
        for size in range(5):
            for groups in combinations_with_replacement(types,size):
                kernel, keep = compress(groups)
                optimum = exhaustive_numbers(k,groups)
                assert optimum == exhaustive_numbers(k,kernel)
                assert optimum == exhaustive_numbers(k,[groups[i] for i in keep])
                count += 1
                shortened += len(kernel) < size
    print(f'{count} exact comparisons; {shortened} shortened independent sides')
