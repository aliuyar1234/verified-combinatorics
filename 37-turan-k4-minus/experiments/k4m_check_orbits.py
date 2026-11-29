"""Check every orbit witness against vertex relabeling, independently of packed products."""

from itertools import combinations
from pathlib import Path
import argparse
import re

if not __debug__:
    raise RuntimeError("Run this verifier with Python assertions enabled.")

p = argparse.ArgumentParser()
p.add_argument("data", type=Path)
p.add_argument("scores", type=Path)
args = p.parse_args()


def chunks(lines, name):
    return [
        [int(x, 16) for x in re.findall(r"0x[0-9a-f]+", line)]
        for line in lines
        if re.match(rf"def {name}[0-9]+ :", line)
    ]


lines = args.data.read_text().splitlines()
colex = sorted(combinations(range(7), 3), key=lambda e: e[::-1])
bit = {e: 1 << i for i, e in enumerate(colex)}
masks = [
    (cols[0] >> (64 * j)) % (2**64)
    for cols in chunks(args.scores.read_text().splitlines(), "batch")
    for j in range(32)
][:8157]


def values(name):
    width, group, n = {
        "host": (35, 32, 8157),
        "kernels": (1435, 4, 5040),
        "expanded": (1435, 4, 8157),
        "vertexMaps": (21, 32, 5040),
        "tokens": (910, 4, 8157),
        "forbidden": (35, 4, 140),
    }[name]
    leaves = [
        int(line.split(" := ")[1], 16)
        for line in lines
        if re.match(r"def " + name + r"Leaf[0-9]+ :", line)
    ]
    return [(leaves[i // group] >> (width * (i % group))) % 2**width for i in range(n)]


assert masks == values("host")
vmap = values("vertexMaps")
matrices = values("kernels")
expansions = values("expanded")
tokens = values("tokens")
assert (
    len(masks) == len(tokens) == len(expansions) == 8157
    and masks[0] == 0
    and len(set(masks)) == 8157
)
assert len(vmap) == len(matrices) == len(set(vmap)) == 5040
perms = []
for i, v in enumerate(vmap):
    order = [(v >> (3 * j)) % 8 for j in range(7)]
    assert sorted(order) == list(range(7))
    dest = [bit[tuple(sorted(order[x] for x in t))] for t in colex]
    assert matrices[i] == sum(d << (41 * (34 - j)) for j, d in enumerate(dest))
    perms.append(dest)
for h, packed in zip(masks, expansions):
    assert packed == sum(((h >> i) % 2) << (41 * i) for i in range(35))
fours = [sum(bit[e] for e in combinations(v, 3)) for v in combinations(range(7), 4)]
bad = sorted({s ^ b for s in fours for b in bit.values() if s & b})
assert len(bad) == 140
assert bad == values("forbidden")
terms = [[i for i in range(35) if h >> i & 1] for h in masks]
counts = [0, 0, 0]
for h, ts in zip(masks, tokens):
    for j in range(35):
        nxt = h | (1 << j)
        tok = (ts >> (26 * j)) % (1 << 26)
        if tok < 140:
            assert nxt & bad[tok] == bad[tok]
            counts[0] += 1
        elif tok == 140:
            assert nxt == h
            counts[1] += 1
        else:
            host, pid = divmod(tok - 141, 5040)
            assert nxt == sum(perms[pid][i] for i in terms[host])
            counts[2] += 1
print("forbidden, present, relabeled", *counts)
