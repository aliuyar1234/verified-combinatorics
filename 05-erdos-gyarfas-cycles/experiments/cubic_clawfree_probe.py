"""Sample simple cubic cores. Independently verify every reported cycle witness."""
import argparse
import random
from collections import Counter


def configuration_graph(n, rng):
    stubs = list(range(n)) * 3
    rng.shuffle(stubs)
    adj = [set() for _ in range(n)]
    for a, b in zip(stubs[::2], stubs[1::2]):
        if a == b or b in adj[a]:
            return None
        adj[a].add(b)
        adj[b].add(a)
    return adj


def cycle_of_length(adj, length):
    def walk(path, used):
        if len(path) == length:
            return tuple(path) if path[0] in adj[path[-1]] else None
        for b in sorted(adj[path[-1]]):
            if b > path[0] and b not in used:
                path.append(b)
                used.add(b)
                result = walk(path, used)
                if result:
                    return result
                path.pop()
                used.remove(b)
        return None

    for a in range(len(adj)):
        result = walk([a], {a})
        if result:
            return result


def probe(adj):
    n = len(adj)
    assert all(len(row) == 3 and a not in row and all(a in adj[b] for b in row)
               for a, row in enumerate(adj))
    power = 4
    while power <= 3 * n:
        for length in range(max(3, (power + 2) // 3), min(n, power // 2) + 1):
            path = cycle_of_length(adj, length)
            if path:
                assert len(set(path)) == length
                assert all(path[(i + 1) % length] in adj[path[i]] for i in range(length))
                # Inflation has one port for each incident core edge. Check its actual cycle.
                ports = []
                for i, v in enumerate(path):
                    prev, nxt = path[i - 1], path[(i + 1) % length]
                    ports.append((v, prev))
                    if i < power - 2 * length:
                        other, = adj[v] - {prev, nxt}
                        ports.append((v, other))
                    ports.append((v, nxt))
                assert len(set(ports)) == len(ports) == power
                assert all(a != b and (a[0] == b[0] or a == b[::-1])
                           for a, b in zip(ports, ports[1:] + ports[:1]))
                return length, power
        power *= 2
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--samples', type=int, default=20, help='accepted graphs per even order')
    parser.add_argument('--seed', type=int, default=64)
    args = parser.parse_args()
    rng = random.Random(args.seed)
    for n in range(30, 61, 2):
        seen = 0
        counts = Counter()
        while seen < args.samples:
            adj = configuration_graph(n, rng)
            if adj is None or cycle_of_length(adj, 3) or cycle_of_length(adj, 4):
                continue
            seen += 1
            result = probe(adj)
            if result is None:
                print('candidate', n, [sorted(row) for row in adj], flush=True)
                return
            counts[result] += 1
        print(f'n={n} samples={seen} (core length, inflated length): {dict(sorted(counts.items()))}')



# A 60-vertex family from pentagonal vertex replacements of K6,6 minus a matching.
# Each side uses a translation-invariant cyclic order of its five incident edges.
def pentagon_family():
    from itertools import permutations
    orders = [(1,) + p for p in permutations(range(2, 6)) if p[0] < p[-1]]
    for left in orders:
        for right in orders:
            adj = [set() for _ in range(60)]
            def link(a, b):
                adj[a].add(b)
                adj[b].add(a)
            for group in range(12):
                for port in range(5):
                    link(5*group + port, 5*group + (port + 1) % 5)
            for i in range(6):
                for p, d in enumerate(left):
                    j = (i+d) % 6
                    link(5*i + p, 5*(6+j) + right.index((-d) % 6))
            yield adj

if __name__ == '__main__':
    main()
    counts = Counter()
    for graph in pentagon_family():
        result = probe(graph)
        if result is None:
            print('candidate', [sorted(row) for row in graph])
        counts[result] += 1
    print('Pentagonal family on 60 vertices:', dict(sorted(counts.items(), key=str)))
