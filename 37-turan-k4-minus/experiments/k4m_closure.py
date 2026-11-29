"""Construct an edge-addition orbit cover using vertex permutations as witnesses."""

from itertools import combinations, permutations
from pathlib import Path
import argparse
import numpy as np

parser = argparse.ArgumentParser()
for arg in ("hosts", "images", "out"):
    parser.add_argument(arg, type=Path)
args = parser.parse_args()
masks = [
    int(v) for n, v in map(str.split, args.hosts.read_text().splitlines()) if n == "7"
]
triples = sorted(combinations(range(7), 3), key=lambda t: t[::-1])
orders = list(permutations(range(7)))
bit = {t: 1 << i for i, t in enumerate(triples)}
fours = [sum(bit[t] for t in combinations(q, 3)) for q in combinations(range(7), 4)]
bad = sorted({m ^ bit[t] for m in fours for t in triples if m & bit[t]})
extensions = []
lookup = {}
for h in masks:
    row = []
    for e in range(35):
        g = h | 1 << e
        if g == h:
            row.append(-1)
            continue
        forbidden = next((i for i, m in enumerate(bad) if m & g == m), None)
        if forbidden is not None:
            row.append(forbidden)
            continue
        lookup[g] = 0
        row.append(g + 140)
    extensions.append(row)
images = np.memmap(args.images, dtype=np.uint64, mode="r").reshape(-1, 5040)
for i, row in enumerate(images):
    for j, v in enumerate(row.tolist()):
        if v in lookup:
            lookup[v] = 1 + i * 5040 + j
assert all(lookup.values())


# For base B=2^41, digit 34 of star(h)*kernel(p) is the relabeled mask.
def expand(h):
    return sum(((h >> i) & 1) << (41 * i) for i in range(35))


def kernel(p):
    return sum(
        bit[tuple(sorted(p[v] for v in t))] << (41 * (34 - i))
        for i, t in enumerate(triples)
    )


def emit_arr(f, name, words):
    width, group = {
        "host": (35, 32),
        "kernels": (1435, 4),
        "expanded": (1435, 4),
        "vertexMaps": (21, 32),
        "tokens": (910, 4),
        "forbidden": (35, 4),
    }[name]
    leaves = []
    for i in range(0, len(words), group):
        assert all(v.bit_length() <= width for v in words[i : i + group])
        v = sum(x << (j * width) for j, x in enumerate(words[i : i + group]))
        tag = f"{name}Leaf{i // group}"
        print(f"def {tag} : Nat := {hex(v)}", file=f)
        leaves.append(tag)

    def tree(a, b, depth):
        if a + 1 == b:
            return leaves[a]
        mid = (a + b) // 2
        body = (
            f"if i < {mid * group} then "
            + tree(a, mid, depth + 1)
            + " else "
            + tree(mid, b, depth + 1)
        )
        if depth % 4 == 0:
            tag = f"{name}Node{a}_{b}"
            print(f"def {tag} (i : Nat) : Nat := {body}", file=f)
            return tag + " i"
        return "(" + body + ")"

    top = tree(0, len(leaves), 0)
    print(
        f"def {name} (i : Nat) : Nat := (({top}) >>> ({width}*(i%{group}))) &&& {hex((1 << width) - 1)}",
        file=f,
    )


with args.out.open("w") as f:
    print(
        "set_option maxRecDepth 16000\nset_option maxHeartbeats 0\nnamespace TuranK4Minus.Orbit",
        file=f,
    )
    emit_arr(f, "host", masks)
    emit_arr(f, "kernels", [kernel(p) for p in orders])
    emit_arr(
        f, "vertexMaps", [sum(v << (3 * i) for i, v in enumerate(p)) for p in orders]
    )
    emit_arr(f, "expanded", [expand(h) for h in masks])
    # Tokens below 140 point to forbidden triples. 140 denotes an existing edge.
    # A larger token gives a representative and its relabeling.
    tokens = [
        [140 if x == -1 else x if x < 140 else 140 + lookup[x - 140] for x in row]
        for row in extensions
    ]
    emit_arr(
        f, "tokens", [sum(x << (26 * i) for i, x in enumerate(row)) for row in tokens]
    )
    emit_arr(f, "forbidden", bad)
    print("end TuranK4Minus.Orbit", file=f)
