"""One-pass leaf transfers, optionally followed by a transfer of center branches."""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, permutations
from round8_transfer import diameter_five, try_roots, rootings, transfers, edges, last_transfer, rooted


def height_two(t):
    """Degree-parity construction for an arbitrary rooted tree of height at most two.

    IDs follow the depth-first numbering of edges(t). Odd-degree roots get zero.
    An even-degree root uses an alpha join with one removed star branch.
    """
    es = edges(t)
    q = len(es)
    if not t:
        return {0: 0}
    if len(t) % 2 == 0:
        # Remove the final branch to keep the other DFS vertex IDs unchanged.
        core = height_two(t[:-1])
        s = len(t[-1])
        base = len(core) - 1
        assert core[0] == 0
        f = {v: s+x for v, x in core.items()}
        f[base+1] = q
        for j in range(s):
            f[base+2+j] = j
    else:
        children = {}
        for u, v in es:
            children.setdefault(u, []).append(v)
        hubs = sorted(children[0], key=lambda u: (not children.get(u),
                      len(children.get(u, ())) % 2 == 0))
        f = {0: 0}
        for i, u in enumerate(hubs, 1):
            f[u] = q - i//2 if i % 2 else i//2
        live = [u for u in hubs if u in children]
        pool = sorted(set(range(1, q+1)) - set(f.values()))
        old_center = q
        if live:
            assert all(q-x in pool for x in pool)
        for i, u in enumerate(live):
            k = len(children[u])
            if i+1 == len(live):
                new = []
            else:
                center = f[u] + f[live[i+1]]
                delta = center - old_center
                assert abs(delta) == 1
                if k % 2:
                    left = (k+delta)//2
                    new = pool[left:left+len(pool)-k]
                else:
                    assert len(pool) % 2 == 0
                    half, trim = len(pool)//2, k//2
                    # Trim both blocks by the same amount. Their starting
                    # indices must increase by trim+delta in total.
                    a = min(trim, trim+delta)
                    b = trim+delta-a
                    new = pool[a:a+half-trim] + pool[half+b:half+b+half-trim]
                assert {center-x for x in new} == set(new)
                old_center = center
            hold = sorted(set(pool) - set(new))
            assert len(hold) == k
            f.update(zip(children[u], hold))
            pool = new
    assert sorted(f.values()) == list(range(q+1))
    assert sorted(abs(f[u]-f[v]) for u, v in es) == list(range(1, q+1))
    return f


def center_transfer(left, right, budget):
    finish = last_transfer(edges(left + (right,)))
    seen = set()
    for l, r in ((left, right), (right, left)):
        for k in (1, 2):
            for selected in combinations(range(len(l)), k):
                attach = tuple(l[i] for i in selected)
                keep = tuple(v for i, v in enumerate(l) if i not in selected)
                for t in rootings(edges(keep + (r + attach,))):
                    if t in seen:
                        continue
                    seen.add(t)
                    steps, _ = transfers(t, budget, finish)
                    if steps is not None:
                        return True
    return False


def check_center_obstruction():
    # Complementing every label exchanges 0 and q, so one orientation suffices.
    for n in range(6, 9):
        for a, b in diameter_five(n):
            es = edges(a + (b,))
            other_center = 1 + len(edges(a))
            free = [v for v in range(n) if v not in (0, other_center)]
            def witness(order):
                f = {0: 0, other_center: n-1, **dict(zip(free, order))}
                return len({abs(f[u]-f[v]) for u, v in es}) == n-1
            if not any(witness(p) for p in permutations(range(1, n-1))):
                assert n == 8 and a == b == (((), ()),)
                print('Smallest fixed-center obstruction:', n, a, b)
                return
    raise AssertionError('missing expected obstruction')


def main():
    cli = ArgumentParser()
    cli.add_argument('--max-n', type=int, default=16)
    cli.add_argument('--budget', type=int, default=100000, help='search nodes per rooting')
    args = cli.parse_args()
    check_center_obstruction()
    for n in range(1, args.max_n + 1):
        shapes = rooted(n, 2)
        for t in shapes:
            height_two(t)
        print(n, 'rooted height at most two', len(shapes), flush=True)
    for n in range(6, args.max_n + 1):
        counts = Counter()
        for left, right in diameter_five(n):
            tree = left + (right,)
            status = try_roots(tree, min(args.budget, 300))
            if status == 'budget' and args.budget > 300:
                status = try_roots(tree, args.budget)
            if status != 'witness' and center_transfer(left, right, args.budget):
                status = 'center transfer'
            counts[status] += 1
        print(n, dict(counts), flush=True)


if __name__ == '__main__':
    main()
