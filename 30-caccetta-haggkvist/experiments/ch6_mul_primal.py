"""Exact, table-independent test of all six-position witnessed-product moments."""

import argparse
import json
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement
from pathlib import Path

from ch6_check import psd_rank
from ch6_hosts import hosts, marked, orbit
from ch_check import digits, encode, flag, pairs


def projection(r, k, s):
    # Pack exactly the arcs used by each moment. Ternary places start with
    # the root type, then the tests, then one extension on each side.
    edges = list(combinations(range(r), 2))
    for z in range(r, r + k):
        edges.extend((u, z) for u in range(r))
    for off in (r + k, r + k + s):
        vertices = range(off, off + s)
        for x in vertices:
            edges.extend((u, x) for u in range(r))
        edges.extend(combinations(vertices, 2))
    weights = {e: 3**j for j, e in enumerate(edges)}
    coeff = [weights.get(e, 0) for e in pairs(6)]
    return [
        [
            sum(w * (code // 3**i % 3) for i, w in enumerate(coeff[start : start + 5]))
            for code in range(243)
        ]
        for start in (0, 5, 10)
    ]


def check_products(cert, *, verbose=True, observe=None, single=False):
    p, q = cert["p"], cert["q"]
    if type(p) is not int or type(q) is not int or not 0 < p < q:
        raise ValueError("invalid threshold")
    weights = dict(cert["weights"])
    if (
        not weights
        or len(weights) != len(cert["weights"])
        or any(type(w) is not int or w <= 0 for w in weights.values())
    ):
        raise ValueError("invalid weights")
    codes = set(hosts(6))
    if len(codes) != 6583 or not weights.keys() <= codes:
        raise ValueError("unrecognized six-vertex host")

    shapes = [
        (r, 6 - r - 2 * s, s) for r in range(1, 5) for s in range(3) if r + 2 * s < 6
    ]
    if single:
        shapes = [shape for shape in shapes if shape[1] == 1]
    tables = [projection(*shape) for shape in shapes]
    hist = [defaultdict(int) for shape in shapes]
    for h, w in weights.items():
        labels = set(orbit(6, h))
        mass = w * (720 // len(labels))
        chunks = [(z % 243, z // 243 % 243, z // 59049) for z in labels]
        for (lo, mid, hi), H in zip(tables, hist, strict=True):
            for a, b, c in chunks:
                H[lo[a] + mid[b] + hi[c]] += mass

    results = []
    for (r, k, s), H in zip(shapes, hist, strict=True):
        B = 3**r
        rootbase = 3 ** (r * (r - 1) // 2)
        flagbase = B**s * 3 ** (s * (s - 1) // 2)

        def canonical_ext(a):
            if s != 2:
                return a
            first = a % B
            second = a // B % B
            edge = a // B**2
            return min(a, second + B * first + B**2 * ((-edge) % 3))

        parentsets = {}
        for t in {code % rootbase for code in H}:
            if flag(t, r, 0) != t:
                continue
            graph = digits(t, r)
            masks = [
                m
                for m in range(1, 2**r)
                if any(
                    all(graph[i][j] == 1 or i == j for i in range(r) if m >> i & 1)
                    for j in range(r)
                )
            ]
            parentsets[t] = list(combinations_with_replacement(masks, k))
        local = []
        for a in range(B):
            rel = [a // 3**i % 3 for i in range(r)]
            local.append(
                [
                    0
                    if all(e == 1 for i, e in enumerate(rel) if m >> i & 1)
                    else q * all(e != 2 for i, e in enumerate(rel) if m >> i & 1) - p
                    for m in range(1 << r)
                ]
            )
        sums = defaultdict(Counter)
        for code, mass in H.items():
            t = code % rootbase
            if t not in parentsets:
                continue
            code //= rootbase
            factors = []
            for j in range(k):
                factors.append(local[code % B])
                code //= B
            a, b = canonical_ext(code % flagbase), canonical_ext(code // flagbase)
            for masks in parentsets[t]:
                z = mass
                for table, m in zip(factors, masks, strict=True):
                    z *= table[m]
                    if not z:
                        break
                if z:
                    sums[t, masks][a, b] += z
        if observe is not None:
            for t, masks_list in parentsets.items():
                for masks in masks_list:
                    observe(r, t, s, masks, sums[t, masks])
        passed = failed = 0
        for (t, masks), M in sums.items():
            try:
                psd_rank(M)
            except AssertionError:
                failed += 1
                if verbose:
                    print("Violated", (r, t, masks, s), flush=True)
            else:
                passed += 1
        results.append((r, k, s, passed, failed))
        if verbose:
            print("r,k,s, nonzero blocks passing, failing:", *results[-1], flush=True)
    return results


def union_rows(cert):
    """Sum the five-root union inequalities without the numerical search tables."""
    rows = Counter()
    p, q = cert["p"], cert["q"]
    for h, w in cert["weights"]:
        g = digits(h, 6)
        for z in range(6):
            roots = tuple(i for i in range(6) if i != z)
            t, masks, _ = marked(encode(g, roots))
            outgoing = sum(1 << i for i, v in enumerate(roots) if g[v][z] == 1)
            incoming = sum(1 << i for i, v in enumerate(roots) if g[z][v] == 1)
            covers = [
                (1 << i) | sum(1 << j for j, v in enumerate(roots) if g[u][v] == 1)
                for i, u in enumerate(roots)
            ]
            for m in range(1, 32):
                if m.bit_count() == 1 or not any(
                    (m >> i & 1) and (m & d) == m for i, d in enumerate(covers)
                ):
                    continue
                val = 0 if m & outgoing else q * int((m & incoming) != m) - p
                rows[t, masks[m]] += w * val
    return rows


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("integer PSD checks require assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("distribution", type=Path)
    parser.add_argument(
        "--union",
        action="store_true",
        help="also test all source-containing union-of-out-neighborhood rows",
    )
    parser.add_argument(
        "--single", action="store_true", help="check only the one-witness Gram blocks"
    )
    args = parser.parse_args()
    cert = json.loads(args.distribution.read_text())
    results = check_products(cert, single=args.single)
    if args.union:
        rows = union_rows(cert)
        print("Union rows:", len(rows), "minimum sum:", min(rows.values()), flush=True)
        if min(rows.values()) < 0:
            raise SystemExit("a union inequality failed")
    if any(row[-1] for row in results):
        raise SystemExit("witnessed-product obstruction check failed")
