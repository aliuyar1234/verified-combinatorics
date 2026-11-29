"""Census of the actual hypotheses of the Round 3 even-order Lean lemmas.

Exhaust all choices of root, cut site, and partners. The arity equivalence
in even_cut_and_swap forces the root to be one of the four degree-two sites.
"""

from collections import Counter
from functools import lru_cache
from pathlib import Path

from round4_two_swaps_table import TABLE, shapes, plans, solve, replay
import argparse
import json

from tree_census import edge, free_code, orient, tree_orders, verify
from run_census import fallback


def dispatch(g, sites):
    if any(all(len(g[w]) >= 3 for w in g[c]) for c in sites):
        return "between_branches"
    if any(
        len(ns) >= 5
        and len(ns) != 6
        and set(sites) <= set(ns)
        and any(len(g[leaf]) == 1 for leaf in ns)
        for ns in g
    ):
        return "center_leaf"
    for r in sites:
        parent, ch = orient(g, r)
        for c in sites:
            if c == r:
                continue
            (z,) = ch[c]
            a, b = (v for v in sites if v not in (r, c))
            if z in (a, b) or b in g[a] or len(g[r]) == len(g[z]) + 1:
                continue
            p = parent[a]
            if len(g) == 12 and p == parent[b] and len(ch[p]) % 2 == 0:
                if len(ch[p]) < 4 and p == r:
                    continue
            return "cut_and_swap"
    return "unmatched"


THREE_ROWS = Path(__file__).with_name("round4_three_cycle_rows.json")


def leaf_extensions(four_rows, three_rows, generate):
    @lru_cache(None)
    def lookup(q, shape, count):
        for mod in (0, q):
            for plan in plans(q, shape):
                key = (plan[1], mod)
                if count == 4:
                    wit = four_rows.get(key)
                else:
                    wit = solve(*key) if generate else three_rows.get(key)
                if wit is not None:
                    if count == 3:
                        three_rows[key] = wit
                    return plan, wit

    def extend(g):
        for leaf, ns in enumerate(g):
            if len(ns) != 1 or len(g[ns[0]]) == 3:
                continue
            vertices = [v for v in range(len(g)) if v != leaf]
            indices = {v: i for i, v in enumerate(vertices)}
            h = [[indices[w] for w in g[v] if w != leaf] for v in vertices]
            sites = [v for v, ns in enumerate(h) if len(ns) == 2]
            if len(sites) not in (3, 4):
                continue
            for shape, context in shapes(h, sites):
                found = lookup(len(h), shape, len(sites))
                if found:
                    q = len(h)
                    labels, sums = replay(q, shape, context, *found)
                    root = context[0]
                    if vertices[root] != ns[0] and sums[root] == q:
                        labels = {e: q - x for e, x in labels.items()}
                    full = {
                        edge(vertices[u], vertices[v]): x
                        for (u, v), x in labels.items()
                    }
                    full[edge(leaf, ns[0])] = q
                    verify(g, full)
                    return (
                        "extend_three_cycle" if len(sites) == 3 else "extend_four_swaps"
                    )

    return extend


def read_rows(path):
    return {
        (tuple((o, tuple(p), w) for o, p, w in row["shape"]), row["modulus"]): row[
            "witness"
        ]
        for row in json.loads(path.read_text())
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--through", type=int, default=16)
    p.add_argument("--generate", action="store_true")
    args = p.parse_args()
    three = {} if args.generate else read_rows(THREE_ROWS)
    extend = leaf_extensions(read_rows(TABLE), three, args.generate)
    direct_path = Path(__file__).with_name("round4_even_direct.json")
    direct = {} if args.generate else json.loads(direct_path.read_text())
    total = Counter()
    for n, trees in tree_orders(args.through):
        if n % 2:
            continue
        stats = Counter()
        first = None
        for g in trees:
            sites = [v for v, ns in enumerate(g) if len(ns) == 2]
            if len(sites) == 4:
                method = dispatch(g, sites)
                if method == "unmatched":
                    method = extend(g) or method
                if method == "unmatched":
                    code = free_code(g)
                    if args.generate:
                        lab = fallback(g, False)
                        verify(g, lab)
                        direct[code] = {
                            "graph": g,
                            "labels": [[u, v, x] for (u, v), x in sorted(lab.items())],
                        }
                    row = direct.get(code)
                    if row:
                        assert [list(ns) for ns in g] == [
                            list(ns) for ns in row["graph"]
                        ]
                        verify(g, {(u, v): x for u, v, x in row["labels"]})
                        method = "finite_certificate"
                stats[method] += 1
                if method == "unmatched" and first is None:
                    first = g
        print(json.dumps(dict(n=n, counts=stats, first_unmatched=first)), flush=True)
        total.update(stats)
    print(json.dumps(dict(total=total)), flush=True)
    if args.generate:
        direct_path.write_text(json.dumps(direct, indent=2) + "\n")
        THREE_ROWS.write_text(
            json.dumps(
                [
                    dict(shape=sh, modulus=m, witness=w)
                    for (sh, m), w in sorted(three.items())
                ],
                separators=(",", ":"),
            )
            + "\n"
        )
