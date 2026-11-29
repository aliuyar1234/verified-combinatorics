"""Generate Lean proof terms for one exact clique order and packing bound.

Usage: patterns.py ORDER BOUND OUTPUT_DIRECTORY
The output directory is the Cert directory under TuzaSplit. igraph supplies
candidate vertex renamings. Lean checks every renaming, cover and packing.
"""

from itertools import combinations
from functools import cache
import re
import sys
from pathlib import Path
import igraph as ig

# One run writes the sharded certificate for one clique order and packing bound.
k, v = map(int, sys.argv[1:3])
if not 4 <= k <= 8 or v < 0 or 2 * v >= k * (k - 1) // 2:
    raise SystemExit("expected 4 <= ORDER <= 8 and 0 <= 2*BOUND < chooseTwo ORDER")
destination = Path(sys.argv[3])
E = list(combinations(range(k), 2))
m = len(E)
full = (1 << m) - 1
V = (1 << k) - 1
endpoints = [1 << a | 1 << b for a, b in E]
induced = [
    sum(1 << i for i, b in enumerate(endpoints) if s & b == b) for s in range(V + 1)
]
triangles = [induced[s] for s in range(V + 1) if s.bit_count() == 3]


@cache
def clique_packing_number(h):
    for t in triangles:
        if t & h == t:
            b = t & -t
            return max(
                clique_packing_number(h ^ b),
                1
                + max(
                    clique_packing_number(h ^ u)
                    for u in triangles
                    if u & b and h & u == u
                ),
            )
    return 0


@cache
def matchings(s):
    out = [(0, 0)]
    for i, e in enumerate(endpoints):
        if s & e == e:
            out += [(a | 1 << i, b | e) for a, b in out if not b & e]
    return sorted([a for a, b in out], key=int.bit_count, reverse=True)


@cache
def can_extend_packing(neighborhoods, h, need):
    """Search for a packing on the remaining centers and surviving clique edges."""
    if need <= clique_packing_number(h):
        return True
    if not neighborhoods or need > sum(
        s.bit_count() // 2 for s in neighborhoods
    ) + clique_packing_number(h):
        return False
    return any(
        can_extend_packing(neighborhoods[1:], h ^ a, need - a.bit_count())
        for a in matchings(neighborhoods[0])
        if a & h == a
    )


def exceeds_bound(neighborhoods):
    return can_extend_packing(
        tuple(sorted(neighborhoods, key=int.bit_count, reverse=True)), full, v + 1
    )


def vertex_covers(missing, centers):
    return [
        min(
            (n for n in range(V + 1) if n & s == n and not missing & induced[s ^ n]),
            key=int.bit_count,
        )
        for s in centers
    ]


def candidate_cover(neighborhoods):
    """Return unbought clique edges and the chosen spokes at each named center."""
    bad = 0
    for s in neighborhoods:
        bad |= induced[s]
    free = [i for i in range(m) if not bad >> i & 1]

    # Prefer deleting any one unbought base to preserve a clique packing.
    free.sort(key=lambda i: -clique_packing_number(full ^ (1 << i)))
    miss = m - 2 * v
    # Try bipartite complements first, choosing least connected endpoints for symmetry.
    cuts = [(induced[V] ^ induced[c] ^ induced[V ^ c]) for c in range(1 << (k - 1))]
    for b in sorted(cuts, key=lambda b: -(b & ~bad).bit_count()):
        indices = [i for i in free if b >> i & 1]
        if len(indices) >= miss:
            return sum(1 << i for i in indices[:miss]), [0] * len(neighborhoods)
    # Include spokes where several bases share a center. Cost for B is m-|B|+sum vc.
    for b in cuts:
        spokes = vertex_covers(b, neighborhoods)
        if m - b.bit_count() + sum(n.bit_count() for n in spokes) <= 2 * v:
            return b, spokes
    # Check all subgraphs of each crossing edge set.
    for cut in cuts:
        b = cut
        while b:
            if b.bit_count() >= miss:
                spokes = vertex_covers(b, neighborhoods)
                if m - b.bit_count() + sum(n.bit_count() for n in spokes) <= 2 * v:
                    return b, spokes
            b = (b - 1) & cut
    raise ValueError(f"no candidate cover for centers {neighborhoods}")


def packing(neighborhoods):
    h = full
    need = v + 1
    ordered = sorted(enumerate(neighborhoods), key=lambda t: -t[1].bit_count())
    result = []
    for j, (idx, s) in enumerate(ordered):
        tail = tuple(t for _, t in ordered[j + 1 :])
        for a in matchings(s):
            if h & a == a and can_extend_packing(tail, h ^ a, need - a.bit_count()):
                result.extend((*e, k + idx) for i, e in enumerate(E) if a >> i & 1)
                h ^= a
                need -= a.bit_count()
                break
    while need > 0:
        t = next(
            t
            for t in triangles
            if t & h == t and clique_packing_number(h ^ t) >= need - 1
        )
        result.append(
            tuple(
                i
                for i in range(k)
                if any(t >> j & 1 and i in e for j, e in enumerate(E))
            )
        )
        h ^= t
        need -= 1
    return result[: v + 1]


def canonicalize(neighborhoods):
    """Return a canonical neighborhood tuple and its embedding into this pattern."""
    g = ig.Graph(
        n=k + len(neighborhoods),
        edges=[
            (a, k + j)
            for j, s in enumerate(neighborhoods)
            for a in range(k)
            if s >> a & 1
        ],
    )
    p = g.canonical_permutation(color=[0] * k + [1] * len(neighborhoods))
    g = g.permute_vertices(p)
    centers = sorted(
        (sum(1 << i for i in g.neighbors(j)), p[j])
        for j in range(k, k + len(neighborhoods))
    )
    return tuple(s for s, _ in centers), p[:k] + [i for _, i in centers]


def lean_list(xs):
    return (
        "["
        + ",".join(
            str(x) if isinstance(x, int) else "(" + ",".join(map(str, x)) + ")"
            for x in xs
        )
        + "]"
    )


def lean_state(neighborhoods):
    return (
        "⟨"
        + str(k + len(neighborhoods))
        + ","
        + lean_list(
            [
                (a, k + j)
                for j, s in enumerate(neighborhoods)
                for a in range(k)
                if s >> a & 1
            ]
        )
        + "⟩"
    )


node_ids = {}
declarations = []
tag = f"K{k}V{v}"
namespace = f"TuzaSplit.Pattern.{tag}"


def name(i):
    return f"n{i}"


def visit(neighborhoods):
    """Build each proof after all of its strictly larger witness patterns."""
    if neighborhoods in node_ids:
        return node_ids[neighborhoods]
    parent = lean_state(neighborhoods)
    if exceeds_bound(neighborhoods):
        body = f"closePacking (ts := {lean_list(packing(neighborhoods))}) rfl"
    elif (
        k >= 7
        and (
            cut := next(
                (
                    a
                    for a in range(1 << k)
                    if a.bit_count() == k // 2
                    and all(
                        min((a & s).bit_count(), ((V ^ a) & s).bit_count()) < 2
                        for s in neighborhoods
                    )
                ),
                None,
            )
        )
        is not None
    ):
        A = [a for a in range(k) if cut >> a & 1]
        B = [a for a in range(k) if not cut >> a & 1]
        replies = []
        for a, aa in combinations(A, 2):
            for b, bb in combinations(B, 2):
                u = (1 << a) | (1 << aa) | (1 << b) | (1 << bb)
                for j in range(len(neighborhoods) + 1):
                    raw = (
                        neighborhoods + (u,)
                        if j == len(neighborhoods)
                        else neighborhoods[:j]
                        + (neighborhoods[j] | u,)
                        + neighborhoods[j + 1 :]
                    )
                    child, w = canonicalize(raw)
                    idx = visit(child)
                    replies.append(
                        f"⟨({a},{aa}),({b},{bb}),{k + j},_,{lean_list(w)},{name(idx)}⟩"
                    )
        body = (
            f"closeCut (A := {lean_list(A)}) (B := {lean_list(B)}) (rs := ["
            + ",\n".join(replies)
            + "]) rfl"
        )
    else:
        b, spokes = candidate_cover(neighborhoods)
        cover = [e for i, e in enumerate(E) if not b >> i & 1] + [
            (a, k + j) for j, s in enumerate(spokes) for a in range(k) if s >> a & 1
        ]
        replies = []
        for i, (a, bv) in enumerate(E):
            if not b >> i & 1:
                continue
            e = endpoints[i]
            for j in range(len(neighborhoods) + 1):
                if j < len(neighborhoods) and e & spokes[j]:
                    continue
                raw = (
                    neighborhoods + (e,)
                    if j == len(neighborhoods)
                    else neighborhoods[:j]
                    + (neighborhoods[j] | e,)
                    + neighborhoods[j + 1 :]
                )
                assert raw != neighborhoods
                child, w = canonicalize(raw)
                idx = visit(child)
                replies.append(f"⟨{a},{bv},{k + j},_,{lean_list(w)},{name(idx)}⟩")
        body = (
            f"closeReplies (C := {lean_list(cover)}) (rs := ["
            + ",\n".join(replies)
            + "]) rfl"
        )
    idx = len(declarations)
    node_ids[neighborhoods] = idx
    declarations.append(f"theorem {name(idx)} : Closed {k} {v} {parent} :=\n  {body}\n")
    return idx


idx = visit(())
destination.mkdir(parents=True, exist_ok=True)
# Small games can import one preceding shard. For the two largest games,
# put leaves first and allow several independent compilation jobs.
layered = k == 8 and v >= 12
if layered:
    depth = {}
    layers = {}
    dependencies = {}
    for i, decl in enumerate(declarations):
        deps = {int(j) for j in re.findall(r",n(\d+)⟩", decl)}
        dependencies[i] = deps
        depth[i] = max((depth[j] + 1 for j in deps), default=0)
        layers.setdefault(depth[i], []).append(i)
    blocks = [
        ids[i : i + 24] for ids in layers.values() for i in range(0, len(ids), 24)
    ]
else:
    blocks = [
        list(range(i, min(i + 64, len(declarations))))
        for i in range(0, len(declarations), 64)
    ]
location = {i: shard for shard, block in enumerate(blocks) for i in block}
for shard, block in enumerate(blocks):
    if layered:
        lanes = 6 if v == 13 else 4
        deps = {location[j] for i in block for j in dependencies[i]}
        if shard >= lanes:
            deps.add(shard - lanes)
    else:
        deps = {shard - 1} if shard else set()
    base = (
        "TuzaSplit.FastPattern"
        if layered and v == 13
        else ("TuzaSplit.CutPattern" if k >= 7 else "TuzaSplit.Pattern")
    )
    imports = (
        "\n".join(f"import TuzaSplit.Cert.{tag}S{d}" for d in sorted(deps))
        or f"import {base}"
    )
    options = (
        "\n\nset_option maxRecDepth 8000\nset_option maxHeartbeats 4000000"
        if layered
        else ""
    )
    src = f"{imports}{options}\n\nnamespace {namespace}\n\n"
    src += "\n".join(
        declarations[i].replace("closePacking", "closeFast")
        if layered and v == 13
        else declarations[i]
        for i in block
    )
    if shard + 1 == len(blocks):
        src += f"\ntheorem checked : Closed {k} {v} (root {k}) := {name(idx)}\n"
    (destination / f"{tag}S{shard}.lean").write_text(src + f"\nend {namespace}\n")
print(k, v, len(declarations), flush=True)
