"""Verify an obstruction to the six-position SDP, using only exact integers."""

import argparse
import itertools
import json
from collections import Counter, defaultdict
from functools import cache
from pathlib import Path

from ch_check import digits, encode, flag


@cache
def witnessed(a_code, k):
    a = digits(a_code, 5)
    return any(all(i == j or a[i][j] == 1 for i in range(k)) for j in range(5))


def psd_rank(counts):
    """Fraction-free symmetric elimination on the nonzero principal submatrix."""
    labels = sorted({i for pair in counts for i in pair})
    m = [[counts[i, j] for j in labels] for i in labels]
    assert all(m[i][j] == m[j][i] for i in range(len(m)) for j in range(i))
    previous, rank = 1, 0
    while m:
        pivot = m[0][0]
        if pivot == 0:
            assert not any(m[0]), "nonzero entry in a zero-diagonal row"
            m = [row[1:] for row in m[1:]]
            continue
        assert pivot > 0, "negative pivot"
        next_m = []
        for row in m[1:]:
            entries = []
            for j in range(1, len(m)):
                value, rem = divmod(pivot * row[j] - row[0] * m[0][j], previous)
                assert rem == 0
                entries.append(value)
            next_m.append(entries)
        m, previous, rank = next_m, pivot, rank + 1
    return rank


def check(cert, *, reduced_psd=False):
    p, q = cert["p"], cert["q"]
    assert type(p) is int and type(q) is int and 0 < p < q
    blocks = defaultdict(Counter)
    degree, induction = Counter(), Counter()
    total = 0
    for h, w in cert["weights"]:
        assert type(h) is int and 0 <= h < 3**15 and type(w) is int and w > 0
        total += w
        a = digits(h, 6)
        for v in itertools.permutations(range(6)):
            assert not (a[v[0]][v[1]] == a[v[1]][v[2]] == a[v[2]][v[0]] == 1)
            for r in (0, 2, 4):
                m = (6 - r) // 2
                root = v[:r]
                t = encode(a, root)
                # A noncanonical labeled type is a simultaneous permutation
                # of rows and columns of its canonical type.
                if flag(t, r, 0) != t:
                    continue
                left = flag(encode(a, v[: r + m]), r + m, r)
                right = flag(encode(a, root + v[r + m :]), r + m, r)
                blocks[r, t][left, right] += w
            f = encode(a, v[:5])
            # Keep even the order of the four free vertices. This checks
            # each possible multiplier without relying on mask reduction.
            degree[f] += w * (q * (a[v[0]][v[5]] == 1) - p)
            for k in range(1, 6):
                if witnessed(f, k):
                    rel = [a[i][v[5]] for i in v[:k]]
                    induction[k, f] += w * (
                        0 if all(x == 1 for x in rel) else q * (2 not in rel) - p
                    )
    assert total > 0 and min(degree.values()) >= 0 and min(induction.values()) >= 0
    if cert.get("regular", False):
        assert all(v == 0 for v in degree.values()), "degree equality failed"
    if reduced_psd:
        from ch6_psd import regular_rank

        ranks = {
            key: regular_rank(block, key[0], p, q)
            for key, block in sorted(blocks.items())
        }
    else:
        ranks = {key: psd_rank(block) for key, block in sorted(blocks.items())}
    print(
        "Threshold",
        p,
        "/",
        q,
        "on",
        len(cert["weights"]),
        "hosts; total integer weight",
        total,
    )
    print(
        "Degree and witnessed rows:",
        len(degree),
        len(induction),
        "minimum integer sums:",
        min(degree.values()),
        min(induction.values()),
    )
    print("Ranks of nonzero canonical Gram blocks:", ranks)
    print("All other rows and blocks vanish. Exact obstruction verified.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable integer checks")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument(
        "--reduced-psd",
        action="store_true",
        help="remove verified null vectors before exact positivity tests",
    )
    args = parser.parse_args()
    check(json.loads(args.certificate.read_text()), reduced_psd=args.reduced_psd)
