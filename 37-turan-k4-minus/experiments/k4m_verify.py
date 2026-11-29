"""Independent exact checker. Uses only the Python standard library."""

from argparse import ArgumentParser
from bz2 import decompress
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, permutations, product
from json import loads
from math import factorial
import re
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run this verifier with Python assertions enabled.")

N = 7
TRIPLES = list(combinations(range(N), 3))  # lex order, unlike the builder
BIT = {t: 1 << i for i, t in enumerate(TRIPLES)}
ORDERS = list(permutations(range(N)))


def edges(mask):
    return [t for t, b in BIT.items() if b & mask]


def canonical(mask):
    es = edges(mask)
    degrees = [sum(v in e for e in es) for v in range(N)]
    groups = [
        [v for v, d in enumerate(degrees) if d == degree]
        for degree in sorted(set(degrees))
    ]
    # Allocate positions by degree and minimize over the remaining bijections.
    best = None
    for choices in product(
        *(permutations(g) if degrees[g[0]] else [g] for g in groups)
    ):
        order = sum(map(tuple, choices), ())
        inverse = dict(zip(order, range(N)))
        image = sum(BIT[tuple(sorted(inverse[v] for v in e))] for e in es)
        if best is None or image < best:
            best = image
    return best


def hosts():
    # Start empty and add EDGES, so completeness follows by deleting one edge.
    frontier = {0}
    four = [sum(BIT[t] for t in combinations(s, 3)) for s in combinations(range(N), 4)]
    while frontier:
        yield from sorted(frontier)
        candidates = set()
        for h in frontier:
            forbidden = h
            for s in four:
                if (s & h).bit_count() == 2:
                    forbidden |= s
            candidates.update(h | b for b in BIT.values() if not b & forbidden)
        frontier = {canonical(h) for h in candidates}


def decode(s):
    _, s = s.split(":")
    assert len(s) % 3 == 0
    return [tuple(int(v) - 1 for v in s[i : i + 3]) for i in range(0, len(s), 3)]


def factor_integer(x, den):
    val = Fraction(x) * den
    assert val.denominator == 1
    return val.numerator


def compile_blocks(published, factor_den):
    blocks = []
    for t, (s, flags, R, D) in enumerate(
        zip(
            published["types"],
            published["flags"],
            published["r_matrices"],
            published["qdash_matrices"],
            strict=True,
        )
    ):
        r = int(s.split(":")[0])
        k = (N + r) // 2
        assert len(R) == len(flags) and all(len(row) == len(D) for row in R)
        assert all(
            len(row) == len(D) - i
            and all(Fraction(x) == (j == 0) for j, x in enumerate(row))
            for i, row in enumerate(D)
        )
        rows = [
            dict((i, factor_integer(x, factor_den)) for i, x in enumerate(row) if x)
            for row in R
        ]
        Q = [
            [sum(a * other.get(j, 0) for j, a in row.items()) for other in rows]
            for row in rows
        ]
        lookup = {}
        for i, flag in enumerate(flags):
            es = decode(flag)
            assert set(e for e in es if max(e) < r) == set(decode(s))
            for suffix in permutations(range(r, k)):
                p = tuple(range(r)) + suffix
                m = sum(BIT[tuple(sorted(p[v] for v in e))] for e in es)
                assert lookup.setdefault(m, i) == i
        blocks.append((r, t, Q, lookup))
    return blocks


def perm_tables():
    # Each image is a sum of images of five disjoint chunks of host bits.
    tables = []
    for j in range(0, len(TRIPLES), 8):
        chunk = TRIPLES[j : j + 8]
        slots = []
        for p in ORDERS:
            bits = [BIT[tuple(sorted(p[v] for v in e))] for e in chunk]
            images = [0]
            for b in bits:
                images += [h | b for h in images]
            slots.append(images)
        tables.append(list(zip(*slots)))
    return tables


def root_scorer(rows, degree_ceiling=None):
    colors = {
        "degrees": [0, 1, 2, 2, 2],
        "floor": [0, 1, 1, 1, 1],
        "ceiling": [0, 1, 1, 1, 1],
        **{f"subset{i}": [0] + [1] * i + [2] * (3 - i) for i in (1, 2, 3)},
        "local11-2": [1, 1, -2, 0, 0, 0],
        "local12-3": [1, 2, -3, 0, 0, 0],
        "local11-1-1": [1, 1, -1, -1, 0, 0],
    }
    by_kind = {key: {} for key in colors}
    for spec in rows:
        kind = spec["kind"]
        partition = colors[kind]
        coeff = spec["weight"]
        assert type(coeff) is int and (kind == "degrees" or coeff >= 0)
        k = len(partition)
        colex = sorted(combinations(range(k), 3), key=lambda t: t[::-1])
        value = spec["colex_mask"]
        assert 0 <= value < 2 ** len(colex)
        edges = [t for j, t in enumerate(colex) if value >> j & 1]
        patterns = set()
        for p in permutations(range(k)):
            if any(partition[j] != partition[p[j]] for j in range(k)):
                continue
            patterns.add(sum(BIT[tuple(sorted(p[j] for j in t))] for t in edges))
        for m in patterns:
            assert m not in by_kind[kind]
            by_kind[kind][m] = coeff
    p4 = sum(BIT[t] for t in combinations(range(4), 3))
    p5 = sum(BIT[t] for t in combinations(range(5), 3))
    p6 = sum(BIT[t] for t in combinations(range(6), 3))
    e0, e1 = BIT[0, 5, 6], BIT[1, 5, 6]
    ab, ac, bc = BIT[0, 1, 6], BIT[0, 2, 6], BIT[1, 2, 6]
    degree = by_kind["degrees"].get
    floor = by_kind["floor"].get
    curvature = by_kind["local11-2"].get
    unequal = by_kind["local12-3"]
    four = by_kind["local11-1-1"]
    ad, bd, cd = BIT[0, 3, 6], BIT[1, 3, 6], BIT[2, 3, 6]

    ceiling = by_kind["ceiling"]
    if ceiling:
        assert degree_ceiling == [28688849, 10**8]
        assert all(w % degree_ceiling[1] == 0 for w in ceiling.values())
    subset = [
        (
            by_kind[f"subset{i}"],
            [sum(BIT[0, j, x] for j in range(1, i + 1)) for x in (4, 5, 6)],
        )
        for i in (1, 2, 3)
        if by_kind[f"subset{i}"]
    ]
    last_edge = BIT[4, 5, 6]

    def score(labeled):
        constant = slope = 0
        for m in labeled:
            root = m & p5
            w = floor(root, 0)
            slope += w
            if ceiling:
                u = ceiling.get(root, 0)
                constant += (u // degree_ceiling[1]) * degree_ceiling[0] - u * bool(
                    m & e0
                )
            for terms, tests in subset:
                coeff = terms.get(m & p4, 0)
                if coeff and all(m & test for test in tests):
                    slope -= coeff
                    constant -= coeff * bool(m & last_edge)
            constant += w * bool(m & e0) + degree(root, 0) * (
                bool(m & e0) - bool(m & e1)
            )
            constant += curvature(m & p6, 0) * (
                2 * bool(m & ac) + 2 * bool(m & bc) - bool(m & ab)
            )
            if unequal:
                constant += unequal.get(m & p6, 0) * (
                    3 * bool(m & ac) + 6 * bool(m & bc) - 2 * bool(m & ab)
                )
            if four:
                constant += four.get(m & p6, 0) * (
                    bool(m & ac)
                    + bool(m & ad)
                    + bool(m & bc)
                    + bool(m & bd)
                    - bool(m & ab)
                    - bool(m & cd)
                )
        return constant, slope

    return score


def auxiliary_scorer(factors):
    """Four-root anchored Hessians and the two-root subset square, in integer units."""
    triples = sorted(combinations(range(5), 3), key=lambda t: t[::-1])
    fours = list(combinations(range(5), 4))
    forbidden = [sum(1 << triples.index(t) for t in combinations(f, 3)) for f in fours]
    kinds = (0, 1, 3)
    flags = [
        [
            m
            for m in range(1024)
            if m & 15 == root and all((m & four).bit_count() < 3 for four in forbidden)
        ]
        for root in kinds
    ]
    dims = list(map(len, flags)) + [2]
    assert dims == [41, 26, 18, 2] and len(factors) == 4
    gram = []
    for F, n in zip(factors, dims, strict=True):
        assert len(F) == n and all(
            len(r) == n and all(type(x) is int for x in r) for r in F
        )
        gram.append(
            [[sum(x * y for x, y in zip(a, b, strict=True)) for b in F] for a in F]
        )

    def rootlookup(last):
        where = (0, 1, 2, 3, last)
        bits = [BIT[tuple(where[i] for i in e)] for e in triples]
        lookup = {
            sum(bit for j, bit in enumerate(bits) if m >> j & 1): (t, i)
            for t, ff in enumerate(flags)
            for i, m in enumerate(ff)
        }
        return sum(bits), lookup

    left, L = rootlookup(4)
    right, R = rootlookup(5)
    a, b, c = BIT[0, 4, 6], BIT[0, 5, 6], BIT[4, 5, 6]
    inside = BIT[0, 1, 4] | BIT[0, 1, 5] | BIT[0, 1, 6]
    r2, r3 = BIT[0, 1, 2], BIT[0, 1, 3]

    def score(labeled):
        intercept = slope = 0
        for m in labeled:
            pair = L.get(m & left)
            if pair is not None:
                t, i = pair
                tt, j = R[m & right]
                assert t == tt
                intercept += gram[t][i][j] * (bool(m & a) + bool(m & b) - bool(m & c))
            if (m & inside) == inside:
                entry = gram[3][bool(m & r2)][bool(m & r3)]
                intercept -= entry * bool(m & c)
                slope -= entry
        return intercept, slope

    return score


def main():
    p = ArgumentParser()
    p.add_argument("record", type=Path)
    p.add_argument(
        "--lean-data",
        type=Path,
        help="also compare each independently derived block total with its Lean input",
    )
    p.add_argument(
        "--lean-roots",
        type=Path,
        help="compare the stationary record and both extra columns with the root table",
    )
    p.add_argument(
        "--check-orbit-score",
        action="store_true",
        help="also compare the contracted ordinary Gram sum on each host",
    )
    args = p.parse_args()
    if args.lean_roots and not args.lean_data:
        p.error("--lean-roots also requires --lean-data")
    cert = loads(args.record.read_text())
    raw = decompress((args.record.parent / cert["published_file"]).read_bytes())
    assert sha256(raw).hexdigest() == cert["published_sha256"]
    published = loads(raw)
    weights = cert["block_weights"]
    assert len(weights) == 14 and all(type(w) is int and w >= 0 for w in weights)
    row_scales = cert.get("flag_multipliers")
    multiplier_den = cert.get("flag_multiplier_denominator", 1)
    assert type(multiplier_den) is int and multiplier_den > 0
    assert row_scales is not None or multiplier_den == 1
    scale = cert["weight_denominator"]
    factor = cert["factor_denominator"]
    assert scale > 0 and factor > 0 and cert["q"] > 0
    extra = (
        root_scorer(cert["root_rows"], cert.get("degree_ceiling"))
        if cert.get("root_rows")
        else None
    )
    blocks = compile_blocks(published, factor)
    if row_scales is not None:
        assert not args.lean_data
        assert len(row_scales) == len(blocks)
        for (_, _, Q, _), vector in zip(blocks, row_scales, strict=True):
            assert len(Q) == len(vector) and all(type(v) is int for v in vector)
    changes = cert.get("replace_columns", [])
    assert not (changes and (args.lean_data or row_scales is not None))
    updated = {}
    for spec in changes:
        t = spec["block"]
        assert type(t) is int and 0 <= t < len(blocks) and t not in updated
        R = published["r_matrices"][t]
        _, _, Q, _ = blocks[t]
        cols = spec["indices"]
        assert len(cols) == len(set(cols)) and all(
            type(j) is int and 0 <= j < len(R[0]) for j in cols
        )
        vectors = spec["rows"]
        assert len(vectors) == len(R) and all(len(v) == len(cols) for v in vectors)
        assert all(type(x) is int for v in vectors for x in v)
        previous = [[factor_integer(row[j], factor) for j in cols] for row in R]
        updated[t] = [
            [
                x
                + sum(
                    a * b - c * d
                    for a, b, c, d in zip(
                        vectors[i], vectors[j], previous[i], previous[j], strict=True
                    )
                )
                for j, x in enumerate(row)
            ]
            for i, row in enumerate(Q)
        ]
    auxiliary = None
    if "integer_factors_file" in cert:
        assert not changes and row_scales is None and not args.lean_data
        raw_factors = decompress(
            (args.record.parent / cert["integer_factors_file"]).read_bytes()
        )
        assert sha256(raw_factors).hexdigest() == cert["integer_factors_sha256"]
        new_factors = loads(raw_factors)
        assert len(new_factors) in (len(blocks), len(blocks) + 4)
        if len(new_factors) > len(blocks):
            auxiliary = auxiliary_scorer(new_factors[len(blocks) :])
        for (_, t, original, _), R in zip(
            blocks, new_factors[: len(blocks)], strict=True
        ):
            assert len(R) == len(original) and len(R[0]) > 0
            assert all(
                len(row) == len(R[0]) and all(type(x) is int for x in row) for row in R
            )
            # Independent exact scalar products of the supplied rational factors.
            sparse_rows = [[(k, x) for k, x in enumerate(row) if x] for row in R]
            updated[t] = [
                [sum(x * row[k] for k, x in v) for row in R] for v in sparse_rows
            ]
    orbit_score = orbit_degree = None
    if args.check_orbit_score:
        from k4m_orbit_score import make_scorer, degree_scorer

        grams = {}
        for _, t, Q, _ in blocks:
            grams[t] = updated.get(t, Q)
            if row_scales is not None:
                v = row_scales[t]
                grams[t] = [
                    [x * v[i] * v[j] for j, x in enumerate(row)]
                    for i, row in enumerate(Q)
                ]
        orbit_score = make_scorer(blocks, grams, weights, BIT)
        if all(row["kind"] == "degrees" for row in cert.get("root_rows", [])):
            orbit_degree = degree_scorer(cert, BIT)
    tables = perm_tables()
    checks = []
    for r in (1, 3, 5):
        k = (7 + r) // 2
        mask = sum(BIT[e] for e in combinations(range(k), 3))
        switch = tuple(range(r)) + tuple(range(k, N)) + tuple(range(r, k))
        idx = {p: i for i, p in enumerate(ORDERS)}
        right = [idx[tuple(switch.index(i) for i in p)] for p in ORDERS]
        # Row tables hold integers of arbitrary size throughout.
        lookup = {
            m: (t, i, Q[i])
            for rr, t, Q, labels in blocks
            if r == rr
            for m, i in labels.items()
        }
        checks.append((mask, right, lookup))
    den = factorial(N) * (factor * multiplier_den) ** 2 * scale
    endpoint = upper_endpoint = max_pub = None
    min_slack = None
    count = 0
    reference = {
        canonical(sum(BIT[e] for e in decode(s)))
        for s in published["admissible_graphs"]
    }
    counts = Counter()
    lean_rows = {}
    root_totals = {}
    if args.lean_data:
        source = args.lean_data.read_text()
        weight_source = args.lean_roots.read_text() if args.lean_roots else source
        if args.lean_roots:
            stated = re.search(r"def weightScale : Nat := (\d+)", weight_source)
            assert stated and int(stated.group(1)) == scale
        weight_line = next(
            line
            for line in weight_source.splitlines()
            if line.startswith("def weights")
        )
        assert list(map(int, re.findall(r"\d+", weight_line))) == weights
        colex = sorted(TRIPLES, key=lambda t: t[::-1])
        batches = [
            line for line in source.splitlines() if re.match(r"def batch[0-9]+ :", line)
        ]
        roots = [
            list(map(lambda s: int(s, 16), re.findall(r"0x[0-9a-f]+", line)))
            for line in weight_source.splitlines()
            if re.match(r"def rootBatch[0-9]+ :", line)
        ]
        assert not args.lean_roots or len(roots) == len(batches)
        for start, line in enumerate(batches):
            fields = [int(word, 16) for word in re.findall(r"0x[0-9a-f]+", line)]
            assert len(fields) == 16
            for lane in range(min(32, 8157 - 32 * start)):
                m, count_edges, *encoded = [(v >> (64 * lane)) % 2**64 for v in fields]
                assert m.bit_count() == count_edges
                h = canonical(sum(BIT[t] for j, t in enumerate(colex) if m & (1 << j)))
                if args.lean_roots:
                    z, t = [(x >> (64 * lane)) % 2**64 for x in roots[start]]
                    root_totals[h] = (z // 2 if z % 2 == 0 else -(z // 2) - 1, t)
                assert h not in lean_rows
                lean_rows[h] = [
                    (x // 2 if x % 2 == 0 else -(x // 2) - 1) for x in encoded
                ]
        assert len(lean_rows) == 8157
    for h in hosts():
        count += 1
        reference.remove(h)
        counts[h.bit_count()] += 1
        chunks = [table[(h >> (j * 8)) & 255] for j, table in enumerate(tables)]
        labeled = [a | b | c | d | e for a, b, c, d, e in zip(*chunks)]
        totals = [0] * len(weights)
        original_sum = 0
        for mask, right, lookup in checks:
            flags = [lookup.get(m & mask) for m in labeled]
            for left, j in zip(flags, right):
                if left is not None:
                    t, left_index, qrow = left
                    rt, index, _ = flags[j]
                    assert rt == t
                    term = qrow[index]
                    if updated:
                        original_sum += term
                        if t in updated:
                            term = updated[t][left_index][index]
                    if row_scales is not None:
                        original_sum += term
                        term *= row_scales[t][left_index] * row_scales[t][index]
                    totals[t] += term
        if args.lean_data:
            assert lean_rows.pop(h) == totals
        base = h.bit_count() * (den // 35)
        score = base + sum(x * w for x, w in zip(totals, weights))
        if orbit_score is not None:
            assert score - base == orbit_score(h), h
        orig = (
            base
            + (
                sum(totals)
                if row_scales is None and not updated
                else original_sum * multiplier_den**2
            )
            * scale
        )
        intercept, slope = extra(labeled) if extra else (0, 0)
        if orbit_degree is not None:
            assert (orbit_degree(h), 0) == (intercept, slope), h
        if args.lean_roots:
            assert root_totals.pop(h) == (intercept, slope)
        score += (factor * multiplier_den) ** 2 * intercept
        total_den = den + (factor * multiplier_den) ** 2 * slope
        if auxiliary is not None:
            aux_intercept, aux_slope = auxiliary(labeled)
            score += scale * aux_intercept
            total_den += scale * aux_slope
        slack = cert["p"] * total_den - cert["q"] * score
        assert slack > 0, h
        min_slack = slack if min_slack is None else min(slack, min_slack)
        if total_den > 0:
            ratio = Fraction(score, total_den)
            endpoint = ratio if endpoint is None else max(ratio, endpoint)
        elif total_den < 0:
            ratio = Fraction(score, total_den)
            upper_endpoint = (
                ratio if upper_endpoint is None else min(upper_endpoint, ratio)
            )
        max_pub = orig if max_pub is None else max(orig, max_pub)
    assert not reference and not lean_rows and not root_totals and count == 8157
    assert Fraction(max_pub, den) == Fraction(published["bound"])
    best = endpoint
    print("classes", count, "edge histogram", sorted(counts.items()))
    if orbit_score is not None:
        print("contracted Gram sums matched on", count, "hosts")
    print("labelings", count * len(ORDERS))
    print("published maximum", Fraction(max_pub, den))
    print("adjusted maximum", best)
    if upper_endpoint is None:
        print("strict interval: thresholds above", best)
    else:
        print("strict interval:", best, upper_endpoint)
    print("minimum host-score margin at target", Fraction(min_slack, cert["q"] * den))


if __name__ == "__main__":
    main()
