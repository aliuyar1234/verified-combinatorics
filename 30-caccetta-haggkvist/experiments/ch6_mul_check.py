"""Check the witnessed-product search tables against direct labeled evaluations."""

import argparse
import json
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations
from pathlib import Path


from ch6_mul_primal import check_products
from ch6_hosts import hosts
from ch6_mul_sdp import load_products
from ch6_witness_square import FEATURE
from ch_check import digits, encode, flag


def direct_counts(h, manifest):
    graph = digits(h, 6)
    grouped = defaultdict(list)
    for bid, r, t, k, s, *parents in manifest:
        grouped[r, t].append((bid, k, s, parents))
    counts = Counter()
    for v in permutations(range(6)):
        for r in range(1, 5):
            root = v[:r]
            typ = encode(graph, root)
            ext = {}
            for bid, k, s, parents in grouped[r, typ]:
                allowed = 0
                for j, mask in enumerate(parents):
                    rel = [
                        graph[u][v[r + j]]
                        for i, u in enumerate(root)
                        if mask & (1 << i)
                    ]
                    if all(e == 1 for e in rel):
                        break
                    allowed += 2 not in rel
                else:
                    if s not in ext:

                        def extension(tail):
                            return (
                                flag(encode(graph, root + tail), r + s, r) if s else 0
                            )

                        ext[s] = sorted(
                            (extension(v[r + k : r + k + s]), extension(v[r + k + s :]))
                        )
                    a, b = ext[s]
                    counts[bid, a, b, allowed] += 1
    return counts


@cache
def original_flag(r, t, s, extension):
    if s == 0:
        return 0
    graph = digits(0, r + s)
    roots = digits(t, r)
    for i in range(r):
        for j in range(r):
            graph[i][j] = roots[i][j]
    for x in range(r, r + s):
        for u in range(r):
            arc = extension % 3
            extension //= 3
            graph[u][x] = arc
            graph[x][u] = (-arc) % 3
    if s == 2:
        graph[r][r + 1] = extension
        graph[r + 1][r] = (-extension) % 3
    return flag(encode(graph, tuple(range(r + s))), r + s, r)


def compare_moments(cert, products, codes):
    weights = dict(cert["weights"])
    masses = [weights.get(h, 0) for h in codes]
    p, q = cert["p"], cert["q"]
    blocks = {}
    for (_, r, t, k, s, *parents), data in products:
        powers = [(q - p) ** i * (-p) ** (k - i) for i in range(k + 1)]
        moment = Counter()
        for h, _, a, b, i, n in data.tolist():
            moment[a, b] += masses[h] * n * powers[i]
        blocks[r, t, s, tuple(parents)] = moment

    def compare(r, t, s, masks, counts):
        key = (r, t, s, masks)
        if key not in blocks:
            return
        expected = blocks.pop(key)
        observed = Counter()
        for (a, b), v in counts.items():
            pair = tuple(sorted((original_flag(r, t, s, a), original_flag(r, t, s, b))))
            observed[pair] += v
        if observed != expected:
            raise ValueError(f"exact moment mismatch for {key}")

    check_products(cert, verbose=False, observe=compare)
    if blocks:
        raise ValueError("unvisited product blocks")


def validate(cert, sample, all_moments):
    products = load_products()
    codes = sorted(hosts(6))
    if len(codes) != 6583:
        raise ValueError("incomplete host enumeration")
    for index in sample:
        direct = direct_counts(codes[index], [meta for meta, _ in products])
        compiled = {}
        for (bid, *_), data in products:
            rows = data[data[:, 0] == index].tolist()
            compiled.update(
                {(bid, a, b, allowed): n for _, _, a, b, allowed, n in rows}
            )
        if direct != compiled:
            raise ValueError(f"count mismatch on {codes[index]}")
    if all_moments:
        compare_moments(cert, products, codes)
    weight = dict(cert["weights"])
    p, q = cert["p"], cert["q"]
    total = 0
    seen = False
    for (bid, r, t, k, s, *parents), data in products:
        if (r, t, s, parents) == (3, 13, 1, [7]):
            seen = True
            for j, _, a, b, i, n in data.tolist():
                total += (
                    weight.get(codes[j], 0)
                    * n
                    * FEATURE.get(a, 0)
                    * FEATURE.get(b, 0)
                    * (q * i - p)
                )
    if not seen:
        raise ValueError("transitive triple block missing")
    return total


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("distribution", type=Path)
    parser.add_argument(
        "--sample", type=int, nargs="+", default=[0, 1, 301, 3291, 6417, 6582]
    )
    parser.add_argument("--all-moments", action="store_true")
    args = parser.parse_args()
    print(
        validate(
            json.loads(args.distribution.read_text()), args.sample, args.all_moments
        )
    )
