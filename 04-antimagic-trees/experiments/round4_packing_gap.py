"""A larger profile requiring a core outside the lowest indices with the nine-pair limit."""

from itertools import combinations, product
from pathlib import Path
import argparse
import json
from round4_two_swaps_table import options, plans, replay, shapes, solve


def example():
    g = [[] for _ in range(7)]

    def add(u, v):
        g[u].append(v)
        g[v].append(u)

    for v in range(6):
        add(v, v + 1)
    sites = []
    for v in range(7):
        for j in range(4 - len(g[v])):
            parent = v
            if j == 0 and v in (0, 2, 4, 6):
                sites.append(len(g))
                g.append([])
                add(v, sites[-1])
                parent = sites[-1]
            leaf = len(g)
            g.append([])
            add(parent, leaf)
    return g, sites


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--generate", action="store_true")
    args = parser.parse_args()
    g, sites = example()
    q = len(g)
    roots = list(shapes(g, sites))
    assert all(not plans(q, shape) for shape, _ in roots)
    print(
        "Order 27. No initial segment core with at most nine pairs fits any of the seven roots."
    )
    indices = set(range(1, 14))
    for shape, ctx in roots:
        for widths in product(*(options(*b) for b in shape)):
            if (
                sum(widths) != 18
                or sum((b[2] - w) % 2 for b, w in zip(shape, widths)) != 2
            ):
                continue
            core = tuple((o, p, w) for (o, p, _), w in zip(shape, widths) if w)
            for t in combinations(sorted(indices), 3):
                if t[0] + t[1] != t[2] and sum(t) != q:
                    continue
                for spare in sorted(indices - set(t)):
                    palette = tuple(sorted(indices - set(t) - {spare}))
                    witness = solve(core, q, palette)
                    if witness:
                        labels, sums = replay(
                            q, shape, ctx, (9, core, widths, [t]), witness
                        )
                        print(
                            f"Verified a two-swap labeling at root {ctx[0]} with indices {palette}, triple {t}, spare {spare}."
                        )
                        print("Residues:", [s % q for s in sums])
                        row = dict(
                            shape=core,
                            indices=palette,
                            modulus=q,
                            witness=witness,
                            triple=t,
                            spare=spare,
                        )
                        path = Path(__file__).with_name("round4_order27_row.json")
                        if args.generate:
                            path.write_text(json.dumps(row) + "\n")
                        else:
                            assert json.loads(path.read_text()) == json.loads(
                                json.dumps(row)
                            )
                        raise SystemExit(0)
    raise AssertionError("No alternative index set found")
