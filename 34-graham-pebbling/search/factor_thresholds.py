"""Compute rooted t-pebbling thresholds from disjoint one-pebble packets."""

from functools import cache
from itertools import combinations_with_replacement

from fiber_check import Geometry

LANES = sum(128 << (8 * i) for i in range(8))


def pack(c):
    return sum(int(x) << (8 * j) for j, x in enumerate(c))


def contained(c, packet):
    return (LANES + c - packet) & LANES == LANES


def one_packets(g, r):
    out = []
    for k in range(1, 9):
        for sites in combinations_with_replacement(range(8), k):
            row = tuple(sites.count(i) for i in range(8))
            c = pack(row)
            if not any(contained(c, p) for p in out) and g.reachable(row, r):
                out.append(c)
    return out


def thresholds(r, maximum=4):
    g = Geometry(r)
    cost = [1 << d for d in g.d[r]]
    width = max(cost)
    if width == 8:
        # A diametral pile costs eight units per delivery. Conversely each
        # disjoint packet of eight can deliver one by factor Class 0.
        return [
            (8 * t, tuple((8 * t - 1) * int(i == cost.index(8)) for i in range(8)))
            for t in range(1, maximum + 1)
        ]
    packets = one_packets(g, r)

    @cache
    def can(c, t):
        return t == 0 or any(contained(c, p) and can(c - p, t - 1) for p in packets)

    ans = [(8, tuple(int(i != r) for i in range(8)))]
    for t in range(2, maximum + 1):
        prev = ans[-1][0]
        # If there is no cheap packet, every pile is below its route cost.
        upper = min(8 * t, max(prev + width, 1 + sum(k - 1 for k in cost)))
        for mass in range(upper - 1, t * width - 2, -1):
            cap = [k - 1 if mass - k >= prev else t * k - 1 for k in cost]
            row = [0] * 8

            def find(i, left, c):
                if i == 8:
                    return tuple(row) if not left and not can(c, t) else None
                for x in range(max(0, left - sum(cap[i + 1 :])), min(left, cap[i]) + 1):
                    row[i] = x
                    bad = find(i + 1, left - x, c + (x << (i * 8)))
                    if bad is not None:
                        return bad
                return None

            bad = find(0, mass, 0)
            if bad is not None:
                ans.append((mass + 1, bad))
                break
        else:
            raise AssertionError("A stack one below the diametral cost must fail")
    return ans


if __name__ == "__main__":
    for r in range(8):
        print(r + 1, *[k for k, _ in thresholds(r)], flush=True)
