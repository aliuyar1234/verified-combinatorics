"""Test the stronger four-leaf zero-label condition at each internal vertex."""
from collections import Counter
from pendant_census import check, rooted_labeling, shapes


def main():
    total = Counter()
    print('order four_leaf_trees internal_root_choices successful', flush=True)
    for n in range(1, 23):
        counts = Counter()
        for name, lengths, edges, _ in shapes(n):
            if name not in ('spider4', 'double33'):
                continue
            counts['cores'] += 1
            for root in range(n):
                if sum(root in edge for edge in edges) < 2:
                    continue
                counts['roots'] += 1
                f = rooted_labeling(edges, root)
                if f is None:
                    print('obstruction', n, name, lengths, root, flush=True)
                    continue
                check(f, edges, n)
                assert f[root] == 0
                counts['success'] += 1
        total.update(counts)
        print(n, counts['cores'], counts['roots'], counts['success'], flush=True)
    print('total', total['cores'], total['roots'], total['success'])


if __name__ == '__main__':
    main()
