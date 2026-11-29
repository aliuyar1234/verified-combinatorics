"""Independently reconstruct a witnessed-product certificate's integer scores."""

import argparse
import json
from collections import defaultdict
from functools import lru_cache
from itertools import permutations
from pathlib import Path

from ch6_verify_exact import host_scores, integer
from ch_check import digits, encode, flag


def factors(cert):
    blocks = defaultdict(list)
    for block in cert["products"]:
        r, t, s = (integer(block[k]) for k in ("roots", "type", "extension"))
        parents = tuple(map(integer, block["parents"]))
        k = len(parents)
        if not (1 <= r <= 4 and 0 <= s <= 2 and k >= 1 and r + k + 2 * s == 6):
            raise ValueError("invalid partition of positions")
        root = digits(t, r)
        if not 0 <= t < 3 ** (r * (r - 1) // 2) or flag(t, r, 0) != t:
            raise ValueError("invalid rooted type")
        for mask in parents:
            if not (
                0 < mask < 2**r
                and any(
                    all(i == j or root[i][j] == 1 for i in range(r) if mask >> i & 1)
                    for j in range(r)
                )
            ):
                raise ValueError("invalid parent mask or missing witness")
        dot = defaultdict(int)
        for d, row in block["factors"]:
            if integer(d) <= 0 or len({a for a, _ in row}) != len(row):
                raise ValueError("invalid weighted square")
            for a, x in row:
                for b, y in row:
                    if integer(a) <= integer(b):
                        dot[a, b] += d * integer(x) * integer(y)
        blocks[r, t, k, s].append((parents, dot))
    return blocks


def independent(cert, *, polynomial=False):
    p, q = cert["p"], cert["q"]
    groups = factors(cert)
    degree = max([1] + [k for r, t, k, s in groups])
    if polynomial:
        # Balanced base expansion recovers every coefficient from a single
        # evaluation at -B. A product of k affine factors has coefficient
        # magnitude at most 2**k. There are only 720 orders per host.
        magnitude = sum(abs(w) for _, _, _, w in cert["linear"])
        for block in cert["squares"] + cert["products"]:
            magnitude += sum(
                d * sum(abs(v) for _, v in row) ** 2 for d, row in block["factors"]
            )
        radix = 1 << (2 * 720 * 32 * max(1, magnitude)).bit_length()
        p, q = -radix, 1
        two = host_scores(dict(cert, p=1, q=2))
        three = host_scores(dict(cert, p=1, q=3))
        score = {h: (three[h] - v) + p * (3 * v - 2 * three[h]) for h, v in two.items()}
    else:
        regular = host_scores(cert)
        score = {h: v * q ** (degree - 1) for h, v in regular.items()}
    shapes = sorted(set((r, k, s) for r, t, k, s in groups))

    @lru_cache(maxsize=300000)
    def contribution(r, t, k, s, edges, a, b):
        value = 0
        for masks, dot in groups[r, t, k, s]:
            z = dot.get((a, b), 0)
            for mask, (incoming, outgoing) in zip(masks, edges, strict=True):
                if (mask & outgoing) == mask:
                    z = 0
                    break
                z *= (0 if mask & incoming else q) - p
            value += z
        return value * q ** (degree - k)

    for h in score:
        graph = digits(h, 6)
        for r, k, s in shapes:
            for roots in permutations(range(6), r):
                t = encode(graph, roots)
                if (r, t, k, s) not in groups:
                    continue
                fresh = tuple(v for v in range(6) if v not in roots)
                edges = {
                    v: (
                        sum(1 << i for i, u in enumerate(roots) if graph[v][u] == 1),
                        sum(1 << i for i, u in enumerate(roots) if graph[u][v] == 1),
                    )
                    for v in fresh
                }
                flags = {
                    tail: flag(encode(graph, roots + tail), r + s, r) if s else 0
                    for tail in permutations(fresh, s)
                }
                for order in permutations(fresh):
                    a, b = sorted((flags[order[k : k + s]], flags[order[k + s :]]))
                    score[h] += contribution(
                        r, t, k, s, tuple(edges[v] for v in order[:k]), a, b
                    )
    if polynomial:
        for h, total in score.items():
            coeff = []
            for i in range(degree + 1):
                d = (total + radix // 2) % radix - radix // 2
                total = (total - d) // radix
                coeff.append((-1) ** i * d)
            if total:
                raise ValueError("polynomial packing overflow")
            score[h] = coeff
    return score


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument(
        "--interval",
        action="store_true",
        help="reconstruct all integer coefficients and isolate both boundary roots",
    )
    args = parser.parse_args()
    cert = json.loads(args.certificate.read_text())
    if args.interval:
        from fractions import Fraction
        from ch6_mul_interval import interval, value, primitive

        polys = independent(cert, polynomial=True)
        c = Fraction(cert["p"], cert["q"])
        scores = {h: value(poly, c) for h, poly in polys.items()}
        for a, b, h in interval(polys, c):
            print(
                "Endpoint",
                h,
                primitive(polys[h].copy()) if h is not None else None,
                "isolated by",
                a,
                b,
            )
    else:
        scores = independent(cert)
    maximum = max((v, h) for h, v in scores.items())
    print("Checked", len(scores), "hosts, maximum score and host", maximum)
    if maximum[0] >= 0:
        raise SystemExit("strict negativity failed")
