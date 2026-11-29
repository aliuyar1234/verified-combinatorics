"""Search rank-five extensions of explicit intersecting cores with cover number four."""

import argparse
import itertools
import json
from collections import Counter
from functools import lru_cache
from math import prod

from pysat.card import CardEnc
from pysat.solvers import Cadical195

from hunt import cover, run


# ProjectionFive.exampleFamily and the second example found by hunt.py --proj5.
CORES = {
    "lean": [
        (0, 0, 0, 2, 0),
        (1, 1, 1, 2, 0),
        (2, 2, 2, 0, 0),
        (3, 3, 2, 1, 0),
        (4, 4, 2, 2, 1),
        (0, 2, 1, 1, 1),
        (2, 3, 1, 2, 2),
        (0, 1, 2, 0, 2),
        (1, 3, 0, 0, 1),
        (0, 4, 1, 0, 0),
        (0, 3, 2, 2, 3),
        (0, 3, 2, 3, 0),
        (0, 3, 3, 2, 0),
    ],
    # ProjectionFive.sixRowExample, with six projected rows.
    "six": [
        (0, 0, 0, 0, 0), (1, 1, 0, 0, 0), (2, 2, 0, 0, 1), (3, 3, 0, 0, 1),
        (4, 4, 0, 1, 0), (5, 5, 1, 0, 0), (1, 0, 1, 1, 1), (3, 2, 2, 1, 0),
        (3, 2, 1, 2, 0), (4, 2, 1, 0, 2), (5, 2, 0, 2, 1), (4, 2, 2, 0, 1),
        (5, 2, 0, 1, 2), (5, 0, 3, 0, 0), (4, 0, 0, 3, 0), (3, 0, 0, 0, 3),
    ],
    "sat": [
        (0, 0, 0, 0, 0),
        (1, 1, 1, 1, 0),
        (2, 2, 0, 1, 2),
        (3, 3, 3, 1, 0),
        (4, 4, 0, 1, 2),
        (0, 3, 1, 5, 2),
        (0, 4, 6, 1, 6),
        (0, 4, 0, 1, 7),
        (4, 3, 3, 1, 0),
        (1, 3, 0, 9, 6),
        (2, 4, 1, 9, 0),
        (1, 3, 11, 1, 0),
        (1, 4, 3, 0, 2),
    ],
}


def intersects(a, b):
    return any(x == y for x, y in zip(a, b))


def parts(seed):
    return [sorted({row[p] for row in seed}) for p in range(5)]


def check_core(core):
    assert all(intersects(a, b) for a, b in itertools.combinations(core, 2))
    assert cover(core, 3) is None and cover(core, 4) is not None
    assert all(len({row[p] for row in core[:5]}) == 5 for p in (0, 1))


def seed_label_cover(patterns, budget):
    """A positive result covers arbitrary fresh labels, including unequal ones."""
    vertices = sorted({(p, x) for row in patterns for p, x in enumerate(row) if x >= 0})
    number = {v: i for i, v in enumerate(vertices, 1)}
    with Cadical195() as solver:
        for row in patterns:
            solver.add_clause([number[p, x] for p, x in enumerate(row) if x >= 0])
        solver.append_formula(CardEnc.atmost(list(number.values()), budget).clauses)
        if not solver.solve():
            return None
        model = set(solver.get_model())
    small = [v for v in vertices if number[v] in model]
    assert len(small) <= budget and all(
        any(row[p] == x for p, x in small) for row in patterns
    )
    return small


def four_covers(family):
    vertices = sorted({(p, x) for row in family for p, x in enumerate(row) if x >= 0})
    masks = {
        v: sum(1 << i for i, row in enumerate(family) if row[v[0]] == v[1])
        for v in vertices
    }
    full = (1 << len(family)) - 1
    return [
        (a, b, c, d)
        for a, b, c, d in itertools.combinations(vertices, 4)
        if (masks[a] | masks[b] | masks[c] | masks[d]) == full
    ]


def require_private(solver, eq, top, core, n, covers):
    """Force a private row at each external coordinate for every supplied four-cover."""
    external = len(core)
    representative = {
        (p, v): i for i, row in enumerate(core) for p, v in enumerate(row)
    }
    for p in range(5):
        possible = [external + 1 + p, *range(external + 6, n)]
        only_p = {}
        for w in possible:
            top += 1
            only_p[w] = top
            for q in range(5):
                hit = eq(w, external, q)
                solver.add_clause([-top, hit if p == q else -hit])
        for query in covers:
            options = []
            for w in possible:
                top += 1
                options.append(top)
                solver.add_clause([-top, only_p[w]])
                for q, value in query:
                    solver.add_clause([-top, -eq(w, representative[q, value], q)])
            solver.add_clause(options)
    return top


def require_disjoint_outside(solver, eq, top, core, n, envelope_covers):
    # Pair intersecting rows greedily. When no pair remains, the unused rows
    # are mutually disjoint, so there are at most two. Thus any family of
    # at most seven rows with matching number at most two has a four-cover.
    # Each four-cover T of the seed must consequently miss at least eight
    # rows outside the seed. For a cover of D(e), the outside family includes
    # e and every row meets e. With eight rows, first pair the seven rows
    # other than e: their unmatched set has odd size at most two, hence one.
    # Pair that last row with e to obtain a four-cover. So nine must survive.
    # The external row always avoids T and is counted separately below.
    representative = {
        (p, v): i for i, row in enumerate(core) for p, v in enumerate(row)
    }
    external = len(core)
    pairs = {}
    for a, b in itertools.combinations(range(external, n), 2):
        top += 1
        pairs[a, b] = top
        for p in range(5):
            solver.add_clause([-top, -eq(a, b, p)])
    # An intersecting rank-five family with cover number four needs nine rows:
    # pad a smaller family to eight. Degree >= 4 gives a three-cover by
    # pairing the remaining four. Two triples in a single column also give
    # a three-cover. Otherwise each column witnesses at most 3+1+1 equal
    # row pairs, but all five columns must witness all 28 pairs.
    # For a core row a, D(a) excludes every core row and includes e.
    for a in range(external):
        residual = {}
        for w in range(external + 1, n):
            top += 1
            residual[w] = top
            for p in range(5):
                solver.add_clause([-top, -eq(a, w, p)])
        if len(residual) < 8:
            solver.add_clause([])
            return top
        cnf = CardEnc.atleast(list(residual.values()), 8, top_id=top)
        solver.append_formula(cnf.clauses)
        top = max(top, cnf.nv)
        # D(a) has no three-cover. In particular it has a witness outside
        # every triple of vertices of the external edge.
        for cols in itertools.combinations(range(5), 3):
            witnesses = []
            for w, disjoint in residual.items():
                top += 1
                witnesses.append(top)
                solver.add_clause([-top, disjoint])
                for p in cols:
                    solver.add_clause([-top, -eq(w, external, p)])
            solver.add_clause(witnesses)
    for query in four_covers(core):
        tight = query in envelope_covers
        needed = 8 if tight else 7
        avoiding = {}
        for w in range(external + 1, n):
            top += 1
            avoiding[w] = top
            for p, value in query:
                solver.add_clause([-top, -eq(w, representative[p, value], p)])
        if len(avoiding) < needed:
            solver.add_clause([])
            return top
        cnf = CardEnc.atleast(list(avoiding.values()), needed, top_id=top)
        solver.append_formula(cnf.clauses)
        top = max(top, cnf.nv)
        # Five-incidence forces a disjoint pair outside every four-cover:
        # an intersecting outside family would itself admit a four-cover.
        choices = []
        for (a, b), disjoint in pairs.items():
            if tight and a == external:
                continue
            top += 1
            choices.append(top)
            solver.add_clause([-top, disjoint])
            solver.add_clause([-top, avoiding[b]])
            if a != external:
                solver.add_clause([-top, avoiding[a]])
        solver.add_clause(choices)
    return top


def residual(
    core, n, exact, iterations, conflicts, all_projections, all_private, outside_pairs
):
    check_core(core)
    if n < len(core) + 6:
        raise ValueError(
            "the external edge and five private witnesses require six slots"
        )
    # Every row disjoint from the external edge meets every member of the core.
    # In exact mode the entire residual is the core. Otherwise compute a cover
    # of the larger family of all rows that meet every core edge.
    family = (
        core
        if exact
        else [
            row
            for row in itertools.product(*(values + [-1] for values in parts(core)))
            if all(intersects(row, edge) for edge in core)
        ]
    )
    small = seed_label_cover(family, 4)
    if small is None:
        raise ValueError(
            "a cover of this residual envelope is needed for private witnesses"
        )
    covers = four_covers(family) if all_private or outside_pairs else []
    external = len(core)
    fixed = core + [(-2,) * 5]

    def constraints(solver, eq, top):
        for p in range(5):
            w = external + 1 + p
            for q in range(5):
                lit = eq(w, external, q)
                solver.add_clause([lit if p == q else -lit])
            for q, value in small:
                b = next(i for i, row in enumerate(core) if row[q] == value)
                solver.add_clause([-eq(w, b, q)])
        if exact:
            for w in range(external + 6, n):
                choices = [eq(w, external, q) for q in range(5)]
                for b in range(external):
                    top += 1
                    choices.append(top)
                    for q in range(5):
                        solver.add_clause([-top, eq(w, b, q)])
                solver.add_clause(choices)
        if not all_projections:
            sel = list(range(top + 1, top + n + 1))
            cnf = CardEnc.atleast(sel, 9)
            solver.append_formula(cnf.clauses)
            top = cnf.nv
            for a, b in itertools.combinations(range(n), 2):
                for q in (0, 1):
                    solver.add_clause([-sel[a], -sel[b], -eq(a, b, q)])
        if outside_pairs:
            top = require_disjoint_outside(solver, eq, top, core, n, set(covers))
        return require_private(solver, eq, top, core, n, covers) if all_private else top

    result = run(
        5,
        n,
        0,
        0,
        iterations,
        conflicts,
        fixed_rows=fixed,
        configure=constraints,
        all_projections=all_projections,
    )
    return dict(
        residual_patterns=len(family),
        private_cover=small,
        available_four_covers=len(covers) if covers else None,
        **result,
    )


@lru_cache(None)
def pattern_masks(widths):
    # Index the Cartesian product in mixed radix. In the bitset for coordinate
    # p, runs of stride equal bits repeat with period stride * widths[p].
    total = prod(widths)
    full = (1 << total) - 1
    columns = []
    for p, width in enumerate(widths):
        stride = prod(widths[p + 1 :])
        repeats = full // ((1 << (stride * width)) - 1)
        first = ((1 << stride) - 1) * repeats
        columns.append([first << (stride * label) for label in range(width)])
    return columns, full


def admissible(seed):
    # Any label outside the seed is represented by -1. Whether a single
    # row meets a disjoint seed pair depends only on this representation.
    domains = [col + [-1] for col in parts(seed)]
    columns, rest = pattern_masks(tuple(map(len, domains)))
    hit = []
    for row in seed:
        mask = 0
        for p, value in enumerate(row):
            mask |= columns[p][domains[p].index(value)]
        hit.append(mask)
    for a, b in itertools.combinations(range(len(seed)), 2):
        if not intersects(seed[a], seed[b]):
            rest &= hit[a] | hit[b]
    while rest:
        first = rest & -rest
        index = first.bit_length() - 1
        row = []
        for values in reversed(domains):
            index, digit = divmod(index, len(values))
            row.append(values[digit])
        yield tuple(reversed(row))
        rest ^= first


def overlaps(exhaustive):
    core = CORES["lean"]
    check_core(core)
    labels = parts(core)
    singles = sorted(
        (p, a, b) for p, col in enumerate(labels) for a in col for b in col
    )
    if exhaustive:
        # Every part-preserving gluing of exactly this many support vertices
        # is a partial bijection within each column.
        def bijective(gluing):
            return (
                len({(p, a) for p, a, b in gluing}) == exhaustive
                and len({(p, b) for p, a, b in gluing}) == exhaustive
            )

        gluings = filter(bijective, itertools.combinations(singles, exhaustive))
    else:
        # Singles are exhaustive. Larger default examples identify zero in
        # distinct coordinates or several labels in a single coordinate.
        gluings = [(x,) for x in singles]
        for count in (2, 3):
            gluings.extend(
                tuple((p, 0, 0) for p in coords)
                for coords in itertools.combinations(range(5), count)
            )
            gluings.extend(
                tuple((p, v, v) for v in labels[p][:count]) for p in range(5)
            )
    sizes = Counter()
    for gluing in gluings:
        rename = {(p, b): a for p, a, b in gluing}
        seed = core + [
            tuple(rename.get((p, x), 5 + x) for p, x in enumerate(row)) for row in core
        ]
        patterns = list(admissible(seed))
        small = seed_label_cover(patterns, 8)
        sizes[len(gluing), len(small) if small is not None else "unresolved"] += 1
        print(
            json.dumps(dict(gluing=gluing, patterns=len(patterns), cover=small)),
            flush=True,
        )
    print(
        json.dumps(
            [dict(overlap=k, cover_size=t, cases=c) for (k, t), c in sizes.items()]
        )
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    commands = cli.add_subparsers(dest="action", required=True)
    commands.add_parser("overlaps").add_argument(
        "--exhaustive", type=int, choices=[1, 2, 3]
    )
    sub = commands.add_parser("residual")
    sub.add_argument("core", choices=list(CORES))
    sub.add_argument("rows", type=int)
    sub.add_argument("--exact", action="store_true")
    sub.add_argument("--outside-pairs", action="store_true")
    sub.add_argument("--all-private", action="store_true")
    sub.add_argument("--all-projections", action="store_true")
    sub.add_argument("--iterations", type=int, default=100)
    sub.add_argument("--conflicts", type=int, default=3000)
    args = cli.parse_args()
    if args.action == "overlaps":
        overlaps(args.exhaustive)
    else:
        print(
            json.dumps(
                dict(
                    parameters=vars(args),
                    **residual(
                        CORES[args.core],
                        args.rows,
                        args.exact,
                        args.iterations,
                        args.conflicts,
                        args.all_projections,
                        args.all_private,
                        args.outside_pairs,
                    ),
                )
            )
        )
