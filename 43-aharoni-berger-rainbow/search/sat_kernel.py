"""Exhaustively test endpoint-incidence patterns for rainbow-free families.

Only the left shore is compressed. Merging two left vertices used by disjoint
sets of colours preserves each colour's matching and can only remove rainbows.
At termination, the colour sets on any two left vertices intersect. Enumerate
their multiplicities recursively, then use SAT to search all right endpoints.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from functools import partial
import itertools
import json
import subprocess
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def patterns(n, m):
    """List all saturated left incidence multisets with m occurrences per colour."""

    def extend(mask, remaining, incidence):
        if not any(remaining):
            yield tuple(incidence)
            return
        if mask == 1 << n:
            return
        bits = [i for i in range(n) if mask >> i & 1]
        # Once mask is past 2**(n-1), skipping its highest bit is impossible
        # for all subsequent masks. This bound avoids dead branches.
        if mask >= 1 << (n - 1) and max(remaining) > remaining[-1]:
            return
        yield from extend(mask + 1, remaining, incidence)
        if all(mask & old for old in incidence):
            for k in range(1, 1 + min(remaining[i] for i in bits)):
                nxt = remaining.copy()
                for i in bits:
                    nxt[i] -= k
                yield from extend(mask + 1, nxt, incidence + [mask] * k)

    yield from extend(1, [m] * n, [])


def canonical_shapes(n, m):
    permutations = []
    for p in itertools.permutations(range(n)):
        permutations.append(
            [sum(1 << p[i] for i in range(n) if t >> i & 1) for t in range(1 << n)]
        )
    for s in patterns(n, m):
        if all(s <= tuple(sorted(image[t] for t in s)) for image in permutations):
            yield s


def one_omission_shapes(n, m):
    """On m+1 vertices, each colour misses exactly one. Partition colours by that vertex."""

    def partitions(k, upper):
        if k == 0:
            yield []
            return
        for first in range(1, min(k, upper) + 1):
            for rest in partitions(k - first, first):
                yield [first] + rest

    for groups in partitions(n, n):
        if len(groups) > m + 1:
            continue
        full = (1 << n) - 1
        start = 0
        vertices = []
        for group in groups:
            mask = full ^ (((1 << group) - 1) << start)
            if mask:
                vertices.append(mask)
            start += group
        vertices.extend([full] * (m + 1 - len(groups)))
        yield tuple(sorted(vertices))


def shore_equalities(n, m):
    var = {}
    pairs = list(itertools.combinations(range(n), 2))
    for a, b in pairs:
        for i, j in itertools.product(range(m), repeat=2):
            var[a, b, i, j] = 1 + len(var)
    clauses = []
    for a, b in pairs:
        for i in range(m):
            for j, k in itertools.combinations(range(m), 2):
                clauses.append([-var[a, b, i, j], -var[a, b, i, k]])
                clauses.append([-var[a, b, j, i], -var[a, b, k, i]])
    for a, b, c in itertools.combinations(range(n), 3):
        for i, j, k in itertools.product(range(m), repeat=3):
            x, y, z = var[a, b, i, j], var[b, c, j, k], var[a, c, i, k]
            clauses.extend(([-x, -y, z], [-x, -z, y], [-y, -z, x]))
    return var, clauses


def formula(n, shape):
    rows = [[j for j, mask in enumerate(shape) if mask >> c & 1] for c in range(n)]
    m = len(rows[0])
    assert all(len(row) == m for row in rows)
    var, clauses = shore_equalities(n, m)
    pairs = list(itertools.combinations(range(n), 2))
    for choice in itertools.product(range(m), repeat=n):
        if len({row[i] for row, i in zip(rows, choice)}) == n:
            clauses.append([var[a, b, choice[a], choice[b]] for a, b in pairs])
    return var, rows, clauses


def solve(n, entry, solver, seconds, cert_dir, anchor_common):
    idx, shape = entry
    var, rows, clauses = formula(n, shape)
    if anchor_common:
        # For n=6, the n=5 closure supplies a rainbow of the first five
        # colours. Name its left endpoints 0,...,4 in colour order. The last
        # two edges of the missing colour have free left endpoints, hence
        # hit distinct chosen right endpoints. Rename these colours 0 and 1.
        assert n == 6 and len(rows[0]) == 7 and shape == (63,) * 7
        for a, b in itertools.combinations(range(n - 1), 2):
            clauses.append([-var[a, b, a, b]])
        clauses.extend(([var[0, n - 1, 0, n - 1]], [var[1, n - 1, 1, n]]))
    dimacs = "p cnf %d %d\n" % (len(var), len(clauses)) + "".join(
        " ".join(str(x) for x in cl) + " 0\n" for cl in clauses
    )
    command = [solver, "-q"]
    if cert_dir:
        cert_dir.mkdir(parents=True, exist_ok=True)
        suffix = "-anchor" if anchor_common else ""
        stem = cert_dir / f"n{n}-m{len(rows[0])}-shape{idx:03d}{suffix}"
        cnf, lrat = stem.with_suffix(".cnf"), stem.with_suffix(".lrat")
        cnf.write_text(dimacs)
        command += ["--lrat", str(cnf), str(lrat)]
    try:
        result = subprocess.run(
            command,
            input=None if cert_dir else dimacs,
            capture_output=True,
            text=True,
            timeout=seconds,
        )
    except subprocess.TimeoutExpired:
        return "UNKNOWN", None
    if result.returncode == 20:
        return "UNSAT", None
    if result.returncode != 10:
        raise RuntimeError(result.stderr + result.stdout)
    # Reconstruct the equality classes of right endpoints, then verify every pick.
    model = {
        int(x)
        for line in result.stdout.splitlines()
        if line.startswith("v ")
        for x in line.split()[1:]
        if int(x) > 0
    }
    edges = [(c, i) for c, row in enumerate(rows) for i in range(len(row))]
    right = {e: k for k, e in enumerate(edges)}
    for (a, b, i, j), v in var.items():
        if v in model:
            r, s = right[a, i], right[b, j]
            right = {e: r if x == s else x for e, x in right.items()}
    family = [
        [(x, right[c, i]) for i, x in enumerate(row)] for c, row in enumerate(rows)
    ]
    assert all(len(set(y for x, y in row)) == len(row) for row in family)
    assert all(
        len({x for x, y in pick}) < n or len({y for x, y in pick}) < n
        for pick in itertools.product(*family)
    )
    return "SAT", family


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("n", type=int)
    ap.add_argument("--size", type=int)
    ap.add_argument("--seconds", type=float, default=30)
    ap.add_argument("--workers", type=int, default=1)
    ap.add_argument("--cert-dir", type=Path)
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--index", type=int)
    modes = ap.add_mutually_exclusive_group()
    modes.add_argument("--common-left", action="store_true")
    modes.add_argument(
        "--one-omission",
        action="store_true",
        help="test a common pool of m+1 left vertices",
    )
    ap.add_argument(
        "--anchor-common",
        action="store_true",
        help="use the n5 result to normalize a rainbow prefix at n6",
    )
    args = ap.parse_args()
    if args.anchor_common and (
        not args.common_left or args.n != 6 or args.size not in (None, 7)
    ):
        ap.error("--anchor-common requires n=6, size=7, and --common-left")
    n, m = args.n, args.size if args.size is not None else args.n + 1
    solver = (
        Path(
            subprocess.check_output(
                ["lean", "--print-prefix"], text=True, cwd=ROOT / "lean"
            ).strip()
        )
        / "bin"
        / "cadical"
    )
    if args.common_left:
        shapes = [((1 << n) - 1,) * m]
    elif args.one_omission:
        shapes = one_omission_shapes(n, m)
    else:
        shapes = canonical_shapes(n, m)
    selected = [
        (i, s) for i, s in enumerate(shapes) if args.index is None or args.index == i
    ]
    if args.list:
        for idx, shape in selected:
            print(idx, shape)
        return
    counts = Counter()
    evaluate = partial(
        solve,
        n,
        solver=solver,
        seconds=args.seconds,
        cert_dir=args.cert_dir,
        anchor_common=args.anchor_common,
    )
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        for (idx, shape), (status, witness) in zip(
            selected, pool.map(evaluate, selected)
        ):
            print(idx, shape, status, flush=True)
            counts[status] += 1
            if witness:
                print(json.dumps(witness))
    print(dict(counts))


if __name__ == "__main__":
    main()
