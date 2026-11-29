"""Generate the orbit and avoiding-row proof for seven projected rows in rank five."""

import argparse
from itertools import combinations, product
from pathlib import Path

import pynauty


def orbit(tails):
    """Return a canonical graph key and the canonical orders of rows and parts."""
    n = len(tails)
    labels = sorted({(p, v) for tail in tails for p, v in enumerate(tail)})
    vertex = {label: n + i for i, label in enumerate(labels)}
    offset = n + len(labels)
    graph = {i: [vertex[p, v] for p, v in enumerate(t)] for i, t in enumerate(tails)}
    for p in range(3):
        graph[offset + p] = [v for (q, _), v in vertex.items() if q == p]
    colors = [set(range(n)), set(range(n, offset)), set(range(offset, offset + 3))]
    g = pynauty.Graph(offset + 3, adjacency_dict=graph, vertex_coloring=colors)
    order = pynauty.canon_label(g)
    return (
        pynauty.certificate(g),
        [v for v in order if v < n],
        [v - offset for v in order if v >= offset],
    )


def extensions(tails):
    bounds = [1 + max((t[p] for t in tails), default=-1) for p in range(3)]
    for t in product(*(range(b + 1) for b in bounds)):
        if all(any(a == b for a, b in zip(t, old)) for old in tails):
            yield t


def pack(row):
    assert all(0 <= a < 16 for a in row)
    return sum(a << (4 * i) for i, a in enumerate(row))


def show(xs):
    return "[" + ",".join(map(str, xs)) + "]"


def full(tails):
    return tuple((i, i, *t) for i, t in enumerate(tails))


def board(rows):
    return show(map(pack, rows))


def embedding(source, target, source_order, target_order, proof):
    if source == target:
        return proof
    rows = [0] * len(target)
    for i, j in zip(target_order[0], source_order[0]):
        rows[i] = j
    parts = [0, 1, 2, 3, 4]
    for p, q in zip(target_order[1], source_order[1]):
        parts[2 + p] = 2 + q
    for p in range(3):
        q = parts[2 + p] - 2
        for i, j in combinations(range(len(rows)), 2):
            assert (target[i][p] == target[j][p]) == (source[rows[i]][q] == source[rows[j]][q])
    return f"(embed _ _ true {show(rows)} {show(parts)} (by decide +kernel) {proof})"


def force_query(rows):
    bounds = tuple(max(row[p] for row in rows) + 1 for p in range(5))
    vertices = [(p, v) for p, b in enumerate(bounds) for v in range(b)]
    domain = []
    # Masks index normalized rows admitted by the current intersecting board.
    mask = {v: 0 for v in vertices}
    old = {v: sum(1 << i for i, a in enumerate(rows) if a[v[0]] == v[1]) for v in vertices}
    board_mask = (1 << len(rows)) - 1
    for row in product(*(range(b + 1) for b in bounds)):
        cover = 0
        for p, v in enumerate(row):
            cover |= old.get((p, v), 0)
        if cover == board_mask:
            bit = 1 << len(domain)
            domain.append(row)
            for p, v in enumerate(row):
                if v < bounds[p]:
                    mask[p, v] |= bit
    domain_mask = (1 << len(domain)) - 1
    best = len(domain) + 1
    query = None
    for a, b, c in combinations(vertices, 3):
        if old[a] | old[b] | old[c] != board_mask:
            continue
        allowed = domain_mask & ~(mask[a] | mask[b] | mask[c])
        if allowed.bit_count() < best:
            best = allowed.bit_count()
            query = (a, b, c)
            kids = allowed
            if not best:
                break
    if query is None:
        raise RuntimeError(f"no three-cover at {rows}")
    return query, [row for i, row in enumerate(domain) if (kids >> i) & 1]


def dispatch(check, kids):
    result = "nilCases"
    for _, proof in reversed(kids):
        result = f"(consCases {proof} {result})"
    literals = show(k for k, _ in kids)
    return f"by\n    rw [show {check} = {literals} by decide +kernel]\n    exact {result}"


class Generator:
    def __init__(self, out):
        self.out = out
        self.out.mkdir(parents=True, exist_ok=True)
        self.forced = 0
        self.links = 0

    def forcing(self, rows, name, projected, lines):
        self.forced += 1
        query, children = force_query(rows)
        kids = []
        for j, x in enumerate(children):
            sub = name + "C" + str(j)
            self.forcing((*rows, x), sub, "false", lines)
            kids.append((pack(x), sub))
        B = board(rows)
        Q = show(f"({p},{v})" for p, v in query)
        subproof = dispatch(f"candidates {B} false {Q}", kids)
        lines.append(
            f"private theorem {name} : Model {B} {projected} → False :=\n"
            f"  forceStep _ {projected} {Q} (by decide +kernel) ({subproof})"
        )

    def run(self):
        # Each row starts (i,i). Only the three trailing labels are stored here.
        initial = ((1, 0, 0), (1, 0, 0), (0, 1, 0), (0, 1, 0), (0, 0, 1))
        layers = {5: [initial]}
        transitions = {}
        for n in (5, 6):
            nxt = []
            classes = {}
            for idx, tails in enumerate(layers[n]):
                kids = []
                for t in extensions(tails):
                    new = (*tails, t)
                    key, row_order, part_order = orbit(new)
                    if key not in classes:
                        classes[key] = (len(nxt), (row_order, part_order))
                        nxt.append(new)
                    j, target_order = classes[key]
                    proof = embedding(
                        new, nxt[j], (row_order, part_order), target_order, f"node{n+1}S{j}"
                    )
                    kids.append((pack((n, n, *t)), proof))
                    self.links += 1
                transitions[n, idx] = kids
            layers[n+1] = nxt

        lines = []
        for n in (7, 6, 5):
            for j, tails in enumerate(layers[n]):
                name = f"node{n}S{j}" if n > 5 else "closeAABBC"
                if n == 7:
                    self.forcing(full(tails), name, "true", lines)
                else:
                    B = board(full(tails))
                    subproof = dispatch(f"candidates {B} true []", transitions[n, j])
                    visibility = "private " if n > 5 else ""
                    lines.append(
                        f"{visibility}theorem {name} : Model {B} true → False :=\n"
                        f"  projectStep _ (by decide +kernel) ({subproof})"
                    )
        data = (
            "import RyserNonIntersecting.FiveSevenCheck\n"
            "\nnamespace RyserNonIntersecting.FiveSevenData\nopen FiveSeven\n"
            "set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\n"
            + "\n\n".join(lines)
            + "\n\nend RyserNonIntersecting.FiveSevenData\n"
        )
        (self.out / "FiveSevenCoreData.lean").write_text(data)
        print("orbits:", [len(layer) for layer in layers.values()])
        print(f"augmentation_links={self.links} forcing_nodes={self.forced}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    Generator(parser.parse_args().out).run()
