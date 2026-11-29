"""Turn isomorphic forcing boards into shared Lean proof steps."""

import pynauty
from pathlib import Path
import argparse

ap = argparse.ArgumentParser(
    description="Canonicalize forcing boards and emit checked Lean proof steps."
)
for arg in ("seeds", "tree", "programs", "directory"):
    ap.add_argument(arg, type=Path)
args = ap.parse_args()

cache = {}


def canon(B):
    key = tuple(sorted(B))
    if key in cache:
        return cache[key]
    n = len(B)
    off = n
    groups = [set(range(n))]
    graph = {i: [] for i in range(n)}
    for p in range(4):
        vals = {r[p] for r in B}
        ids = {v: i + off for i, v in enumerate(sorted(vals))}
        groups.append(set(ids.values()))
        for i, r in enumerate(B):
            graph[i].append(ids[r[p]])
        off += len(ids)
    g = pynauty.Graph(off, adjacency_dict=graph, vertex_coloring=groups)
    perm = pynauty.canon_label(g)
    permrows = [j for j in perm if j < n]
    board = tuple(
        tuple(
            next(k for k, i in enumerate(permrows) if B[i][p] == B[j][p])
            for p in range(4)
        )
        for j in permrows
    )
    # Respective sorted lookup needed to recover row order in another board.
    order = tuple(B[j] for j in permrows)
    cache[key] = board, order
    return board, order


def unpack(n):
    return tuple(n >> (4 * p) & 15 for p in range(4))


sols = {}
trees = []


def read(board):
    pair, length, *tail = next(nodes).split()
    length = int(length)
    vs = list(map(int, tail))
    q = vs[:length]
    count, *codes = vs[length:]
    size, prog = next(progs).split()
    key, order = canon(board)
    fresh = tuple(1 + max(x[p] for x in board) for p in range(4))
    kids = []
    for j in range(count):
        x = unpack(codes[2 * j] if pair == "P" else codes[j])
        b = board if x in board else (*board, x)
        y = ()
        if pair == "P":
            y = unpack(codes[2 * j + 1])
            y1 = tuple(v + int(v == x[p] == fresh[p]) for p, v in enumerate(y))
            if y1 not in b:
                b = (*b, y1)
        kids.append((x, y, read(b)))
    obj = (board, order, pair, q, int(size), prog, kids)
    weight = int(size) + sum(sols[k][0] for x, y, k in kids)
    if key not in sols or sols[key][0] > weight:
        sols[key] = (weight, obj)
    return key


with args.tree.open() as nodes, args.programs.open() as progs, args.seeds.open() as ss:
    for line in ss:
        cells = list(map(int, line.split()))
        roots = tuple(tuple(cells[j : j + 4]) for j in range(0, 28, 4))
        trees.append((roots, read(roots)))
needed = set()


def visit(key):
    if key in needed:
        return
    needed.add(key)
    for x, y, k in sols[key][1][-1]:
        visit(k)


for _, k in trees:
    visit(k)
print(len(sols), len(needed), sum(sols[k][1][4] for k in needed), flush=True)
db = {k: sols[k][1] for k in sorted(needed)}


def show_board(b):
    return "[" + ",".join("[" + ",".join(map(str, r)) + "]" for r in b) + "]"


def pack(r):
    return sum(v << (4 * p) for p, v in enumerate(r))


def lean_embedding(source, target, proof):
    if source == target:
        return proof
    _, source_order = canon(source)
    _, target_order = canon(target)
    corr = dict(zip(target_order, source_order))
    ids = sum(source.index(corr[r]) << (5 * i) for i, r in enumerate(target))
    pairs = [(p, corr[r][p], r[p]) for r in target for p in range(4)]
    enc = sum(v << (4 * (16 * p + u)) for p, u, v in set(pairs))
    dec = sum(u << (4 * (16 * p + v)) for p, u, v in set(pairs))
    return f"(useEmbedding _ _ {ids} {enc} {dec} (by decide +kernel) {proof})"


ids = {k: j for j, k in enumerate(db)}
path = args.directory
path.mkdir(parents=True, exist_ok=True)
module = "RyserNonIntersecting.WhiteTrees"


def header(imports):
    return (
        "".join(f"import {i}\n" for i in imports)
        + """
namespace RyserNonIntersecting.WhiteSearch
set_option maxRecDepth 100000
set_option maxHeartbeats 0
"""
    )


def save(name, imports, body):
    (path / f"{name}.lean").write_text(
        header(sorted(set(imports)))
        + "\n"
        + body
        + "\nend RyserNonIntersecting.WhiteSearch\n"
    )


locations = {}
for depth in sorted({len(k) for k in db}, reverse=True):
    layer = [k for k in db if len(k) == depth]
    for offset in range(0, len(layer), 40):
        name = f"L{depth}B{offset // 40}"
        imports = ["RyserNonIntersecting.WhiteEmbedding"]
        body = []
        for k in layer[offset : offset + 40]:
            b, order, kind, q, steps, prog, kids = db[k]
            kids_data = []
            children = []
            for x, y, ck in kids:
                child = b if x in b else (*b, x)
                if y:
                    fresh = [max(r[p] for r in b) + 1 for p in range(4)]
                    norm = tuple(
                        v + int(v == x[p] == fresh[p]) for p, v in enumerate(y)
                    )
                    if norm not in child:
                        child = (*child, norm)
                kids_data.append(f"(rowOf {pack(x)},rowOf {pack(y)})")
                children.append(lean_embedding(child, db[ck][0], f"board{ids[ck]}"))
                imports.append(locations[ck])
            cert = "noKids"
            for child in reversed(children):
                cert = f"(consKids {child} {cert})"
            pair = "true" if kind == "P" else "false"
            query = sum(v << (6 * i) for i, v in enumerate(q))
            body.append(
                f"theorem board{ids[k]} : Model {show_board(b)} → False :=\n  step _ {pair} (queryOf {len(q)} {query}) [{','.join(kids_data)}] {steps} 0x{prog} (by decide +kernel) {cert}\n"
            )
            locations[k] = module + "." + name
        save(name, imports, "\n".join(body))
body = []
for i, (b, k) in enumerate(trees, 1):
    proof = lean_embedding(b, db[k][0], f"board{ids[k]}")
    body.append(f"theorem seed{i} : Model {show_board(b)} → False := {proof}")
save("Roots", [locations[k] for b, k in trees], "\n".join(body))
