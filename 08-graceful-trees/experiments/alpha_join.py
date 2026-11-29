"""Test threshold amalgamation on the five-leg census."""
from itertools import combinations
from pendant_census import check, rooted_labeling, shapes


def cut_bounds(f, edges):
    return (max(min(f[u], f[v]) for u, v in edges),
            min(max(f[u], f[v]) for u, v in edges))


def main():
    joined = exceptional = 0
    for n in range(6, 17):
        for name, lengths, edges, legs in shapes(n):
            if name != 'spider5':
                continue
            if lengths == (2,) * 5:
                f = rooted_labeling(edges, 0)
                check(f, edges, n)
                exceptional += 1
                continue
            left, right = next(pair for pair in combinations(range(5), 2)
                               if any(lengths[i] != 2 for i in pair))
            vertices = {0, *legs[left][1], *legs[right][1]}
            path = [(u, v) for u, v in edges if u in vertices and v in vertices]
            core = [e for e in edges if e not in path]
            def crosses(g):
                lower, upper = cut_bounds(g, path)
                return lower < upper
            g = rooted_labeling(path, 0, accept=crosses)
            h = rooted_labeling(core, 0)
            assert g is not None and h is not None
            cut, _ = cut_bounds(g, path)
            g = {v: cut-x if x <= cut else len(path)+cut+1-x for v, x in g.items()}
            assert g[0] == cut
            f = {v: x if x <= cut else x+len(core) for v, x in g.items()}
            f.update({v: cut+x for v, x in h.items()})
            check(f, edges, n)
            joined += 1
    print(f'{joined} threshold joins and {exceptional} all-length-two exception verified')


if __name__ == '__main__':
    main()
