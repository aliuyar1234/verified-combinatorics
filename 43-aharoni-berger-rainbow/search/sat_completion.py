"""Test *all* two-colour completions of an explicit (n-2)-colour prefix."""

import argparse
import functools
import itertools
from math import gcd
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def make_prefix(n, kind):
    m = n + 1
    if kind == "tight-control":
        return [[(i, (i + c) % n) for i in range(n)] for c in range(n - 2)]
    if kind == "cyclic":
        return [[(i, (i + c) % m) for i in range(m)] for c in range(n - 2)]
    if kind == "two-shifts":
        return [[(i, (i + c % 2) % m) for i in range(m)] for c in range(n - 2)]
    if kind == "padded":
        return [[(i, (i + c) % n) for i in range(n)] + [(n, n)] for c in range(n - 2)]
    raise ValueError(kind)


def extensions(n, prefix):
    # Preserve the prefix support. Each other vertex used by both new colours
    # gets its own fresh label. The single-colour vertices of either row can
    # use the remaining fresh labels injectively; merging only adds conflicts.
    m = len(prefix[0])
    left_size = 1 + max(x for row in prefix for x, y in row)
    right_size = 1 + max(y for row in prefix for x, y in row)
    L, R = left_size + m, right_size + m

    def bit(i, limit):
        return 1 << i if i < limit else 0

    binary_rows = [[(1 << i, 1 << j) for i, j in row] for row in prefix]

    @functools.cache
    def extends(k, left, right):
        if k == len(prefix):
            return True
        return any(
            extends(k + 1, left | x, right | y)
            for x, y in binary_rows[k]
            if not left & x and not right & y
        )

    # One Boolean per possible edge per new colour.
    def edge(c, x, y):
        return 1 + (c * L + x) * R + y

    last = 2 * L * R
    clauses = []

    def fresh():
        nonlocal last
        last += 1
        return last

    for c in range(2):
        occupied = []
        for x in range(L):
            row = [edge(c, x, y) for y in range(R)]
            clauses.extend([[-u, -v] for u, v in itertools.combinations(row, 2)])
            flag = fresh()
            occupied.append(flag)
            clauses.append([-flag] + row)
        for y in range(R):
            col = [edge(c, x, y) for x in range(L)]
            clauses.extend([[-u, -v] for u, v in itertools.combinations(col, 2)])
        # at least m occupied rows. A true kth threshold in the current
        # prefix requires either the old threshold or one new occupied row
        # together with the previous threshold.
        prev = []
        for flag in occupied:
            nxt = [fresh() for k in range(min(m, len(prev) + 1))]
            for j, t in enumerate(nxt):
                old = [prev[j]] if j < len(prev) else []
                clauses.append([-t, flag] + old)
                if j:
                    clauses.append([-t, prev[j - 1]] + old)
            prev = nxt
        clauses.append([prev[-1]])

    for x, u in itertools.combinations(range(L), 2):
        left = bit(x, left_size) | bit(u, left_size)
        for y, v in itertools.combinations(range(R), 2):
            right = bit(y, right_size) | bit(v, right_size)
            if extends(0, left, right):
                clauses.extend(
                    (
                        [-edge(0, x, y), -edge(1, u, v)],
                        [-edge(0, u, v), -edge(1, x, y)],
                        [-edge(0, x, v), -edge(1, u, y)],
                        [-edge(0, u, y), -edge(1, x, v)],
                    )
                )
    return last, clauses, edge, L, R


def rotations(n, padded):
    # x -> u*x, y -> u*y + v carries each shift d to u*d+v. With
    # padding, the spare vertex on each shore is fixed by this operation.
    order = n if padded else n + 1
    units = [u for u in range(order) if gcd(u, order) == 1]
    for shifts in itertools.combinations_with_replacement(range(order), n - 2):
        if shifts[0] != 0:
            continue
        if any(
            tuple(sorted((u * (d - d0)) % order for d in shifts)) < shifts
            for u in units
            for d0 in set(shifts)
        ):
            continue
        rows = [[(x, (x + d) % order) for x in range(order)] for d in shifts]
        if padded:
            rows = [row + [(order, order)] for row in rows]
        yield shifts, rows


def two_permutations(n):
    """Prefixes using at most two perfect matchings on one common board."""
    m = n + 1

    def partitions(k, upper):
        if k == 0:
            yield []
        for a in range(1, min(k, upper) + 1):
            for tail in partitions(k - a, a):
                yield [a] + tail

    fixed = [(x, x) for x in range(m)]
    yield ("one",), [fixed] * (n - 2)
    # Relabel the first permutation to the identity. Conjugating the second
    # leaves only its cycle lengths. Swapping the two inverts the quotient
    # permutation, which has the same cycle lengths.
    for blocks in partitions(m, m):
        if max(blocks) == 1:
            continue
        start = 0
        other = []
        for length in blocks:
            other.extend((start + i, start + (i + 1) % length) for i in range(length))
            start += length
        for draws in range(1, 1 + (n - 2) // 2):
            yield (tuple(blocks), draws), [fixed] * (n - 2 - draws) + [other] * draws


def solve(n, prefix, seconds, cadical):
    size = len(prefix[0])
    last, clauses, edge, L, R = extensions(n, prefix)
    data = "p cnf %d %d\n" % (last, len(clauses)) + "".join(
        " ".join(map(str, cl)) + " 0\n" for cl in clauses
    )
    result = subprocess.run(
        [cadical, "-q", "-t", str(seconds)], input=data, text=True, capture_output=True
    )
    if result.returncode == 10:
        model = {
            int(k)
            for line in result.stdout.splitlines()
            if line.startswith("v ")
            for k in line.split()[1:]
        }
        suffix = [
            [(x, y) for x in range(L) for y in range(R) if edge(c, x, y) in model]
            for c in range(2)
        ]
        for row in suffix:
            assert (
                len({x for x, y in row}) == len({y for x, y in row}) == len(row) >= size
            )
        family = prefix + [row[:size] for row in suffix]
        assert not any(
            len({x for x, y in pick}) == len({y for x, y in pick}) == n
            for pick in itertools.product(*family)
        )
        return "SAT", family
    elif result.returncode == 20:
        return "UNSAT", None
    elif result.returncode == 0:
        return "UNKNOWN", None
    else:
        raise RuntimeError(result.stderr)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("n", type=int)
    ap.add_argument(
        "kind",
        choices=[
            "cyclic",
            "two-shifts",
            "padded",
            "all-cyclic",
            "all-padded",
            "all-two",
            "tight-control",
        ],
    )
    ap.add_argument("--seconds", type=int, default=60)
    args = ap.parse_args()
    if args.n < 3:
        ap.error("at least three colours required")
    cadical = (
        Path(
            subprocess.check_output(
                ["lean", "--print-prefix"], cwd=ROOT / "lean", text=True
            ).strip()
        )
        / "bin"
        / "cadical"
    )
    if args.kind == "all-two":
        prefixes = two_permutations(args.n)
    elif args.kind.startswith("all-"):
        prefixes = rotations(args.n, args.kind == "all-padded")
    else:
        prefixes = [(args.kind, make_prefix(args.n, args.kind))]
    for key, prefix in prefixes:
        status, family = solve(args.n, prefix, args.seconds, cadical)
        print(args.n, args.kind, key, status, flush=True)
        if family is not None:
            print(family)


if __name__ == "__main__":
    main()
