"""Enumerate four-site rooted profiles and generate large-order Lean certificates.

A unary vertex has at most one unary child. Its component is a path, whose
head has a regular parent. Each key records one multiset of path lengths
per parent, and that parent's smallest width in its capacity class.
"""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product
from pathlib import Path

from round4_two_swaps_table import options, solve

LEAN = Path(__file__).resolve().parents[1] / "lean/AntimagicTrees/FourProfileRows.lean"


def parent_groups():
    groups = [
        g for k in range(1, 5)
        for g in combinations_with_replacement(range(1, 5), k)
        if sum(g) <= 4
    ]
    for m in range(1, 5):
        for t in combinations_with_replacement(groups, m):
            if sum(map(sum, t)) == 4:
                yield t


def profiles():
    seen = set()
    for groups in parent_groups():
        for widths in product(*(range(max(2, len(g)), len(g) + 4) for g in groups)):
            key = tuple(sorted(zip(groups, widths)))
            if key not in seen:
                seen.add(key)
                yield key


def capacity(key, spares):
    result = []
    site = 0
    for chains, width in key:
        heads = []
        children = []
        for length in chains:
            heads.append(site)
            for j in range(length):
                children.append((site, (site+1,) if j+1 < length else (), 1))
                site += 1
        result.append((-1, tuple(heads), width))
        result.extend(children)
    if sum(w for _, w in key) % 2:
        result.append((-1, (), 3))
    return tuple(result) + tuple((-1, (), w) for w in spares)


@lru_cache(None)
def find(rows):
    candidates = []
    for sizes in product(*(options(*r) for r in rows)):
        if sum(sizes) % 2 or not 4 <= sum(sizes) <= 18:
            continue
        core = tuple(sorted((o, p, k) for (o, p, _), k in zip(rows, sizes) if k))
        candidates.append((sum(sizes)//2, core, sizes))
    for e, core, sizes in sorted(candidates):
        witness = solve(core, 0)
        if witness:
            inc, swaps, blocks = witness
            available = list(zip(core, blocks))
            ordered = []
            for (o, p, _), width in zip(rows, sizes):
                labels = ()
                if width:
                    j = next(i for i, (row, _) in enumerate(available)
                             if row == (o, p, width))
                    _, labels = available.pop(j)
                ordered.append((o, p, labels))
            assert not available
            return e, inc, swaps, tuple(ordered)
    return None


def realize(key, spares):
    """Construct a genuine large odd tree with exactly the requested local widths."""
    from tree_census import orient
    graph = [[]]
    address = []
    current = 0

    def child(v):
        w = len(graph)
        graph.append([v])
        graph[v].append(w)
        return w

    # Attach the next parent below a terminal site of the preceding group.
    # With a non-owning root, even the profiles with all widths two occur.
    for index, (chains, width) in enumerate(key):
        p = child(current)
        address.append(p)
        for length in chains:
            current = p
            for _ in range(length):
                current = child(current)
                address.append(current)
            child(current)
        for _ in range(width - len(chains)):
            child(p)
        current = graph[current][-1]  # use this terminal's regular child for the next parent
        if index + 1 < len(key):
            child(current)  # the next parent supplies its other child
    # The final terminal remains a leaf. Pad the root, preserving odd order.
    for w in spares:
        p = child(0)
        for _ in range(w):
            child(p)
    while len(graph) < 57 or len(graph) % 2 == 0 or len(graph[0]) < 3:
        child(0)
    _, kids = orient(graph, 0)
    expected = capacity(key, ())[:len(address)]
    sites = [v for v, (owner, _, _) in zip(address, expected) if owner >= 0]
    for v, (_, pins, width) in zip(address, expected, strict=True):
        assert len(kids[v]) == width
        assert {sites[i] for i in pins} == set(kids[v]).intersection(sites)
    assert sum(len(ns) == 2 for ns in graph) == 4
    other_odd = any(len(ch) % 2 for v, ch in enumerate(kids) if v not in address)
    return graph, other_odd


def literal(xs):
    return "[" + ",".join(map(str, xs)) + "]"


def core_literal(hit):
    e, inc, swaps, blocks = hit
    lookup = lambda xs: "fun i => " + literal(xs) + "[i.val]!"
    data = []
    for owner, pins, labels in blocks:
        o = "none" if owner < 0 else f"some {owner}"
        data.append(f"⟨{o},{literal(pins)},{len(labels)},{literal(labels)}⟩")
    return f"⟨0,{literal(range(1,e+1))},{lookup(inc)},{lookup(swaps)},{literal(data)}⟩"


def generate(table):
    source = """import AntimagicTrees.FourProfileExtraction

namespace AntimagicTrees

-- Generated by experiments/round6_abstract_profiles.py --generate.
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

abbrev FourGroups := List (List Nat × Nat)
abbrev FourCapacity := Option (Fin 4) × List (Fin 4) × Nat

private def layoutGroup (start : Nat) (group : List Nat × Nat) : List FourCapacity := Id.run do
  let mut site := start
  let mut heads := []
  let mut sites := []
  for length in group.1 do
    heads := heads ++ [Fin.ofNat 4 site]
    for j in List.range length do
      let pins := if j+1 < length then [Fin.ofNat 4 (site+1)] else []
      sites := sites ++ [(some (Fin.ofNat 4 site),pins,1)]
      site := site+1
  return (none,heads,group.2) :: sites

def fourProfileCapacity (groups : FourGroups) (spare : Nat) : List FourCapacity := Id.run do
  let mut layout := []
  let mut start := 0
  for group in groups do
    layout := layout ++ layoutGroup start group
    start := start + group.1.sum
  if (groups.map Prod.snd).sum % 2 = 1 then
    layout := layout ++ [(none,[],3)]
  return layout ++ [(none,[],spare),(none,[],spare)]

def FitsFourProfile (groups : FourGroups) (spare : Nat) (core : SignedCore 4) : Prop :=
  core.Valid ∧ core.modulus=0 ∧ 2≤core.indices.length ∧
  core.indices=(List.range core.indices.length).map (·+1) ∧
  let caps := fourProfileCapacity groups spare
  caps.length=core.blocks.length ∧ ∀ pair∈caps.zip core.blocks,
    pair.1.1=pair.2.owner ∧ pair.1.2.1=pair.2.pins ∧
    pair.2.width≤pair.1.2.2 ∧ pair.1.2.2-pair.2.width≠1

instance (groups spare core) : Decidable (FitsFourProfile groups spare core) := by
  unfold FitsFourProfile
  infer_instance

"""
    # Separate checks keep elaboration and reduction depth bounded.
    entries = []
    for i, (key, alternatives) in enumerate(table):
        groups = literal(f"({literal(g)},{w})" for g,w in key)
        certs = []
        for spare, hit in alternatives.items():
            name = f"profile{i}Reserve{spare}"
            source += f"private def {name} : SignedCore 4 := {core_literal(hit)}\n"
            source += f"private theorem {name}_ok : FitsFourProfile {groups} {spare} {name} := by decide\n"
            certs.append(name)
        entries.append((groups, *certs))
    source += "\ndef fourProfileTable : List (FourGroups × SignedCore 4 × SignedCore 4) := [\n  "
    source += ",\n  ".join(f"({g},{a},{b})" for g,a,b in entries) + "]\n\n"
    source += """theorem fourProfileTable_checked : ∀ row∈fourProfileTable,
    FitsFourProfile row.1 2 row.2.1 ∧ FitsFourProfile row.1 3 row.2.2 := by
  unfold fourProfileTable
"""
    # Use the checked row proofs directly, without unfolding the full table again.
    source += "".join(
        f"  refine List.forall_mem_cons.mpr ⟨⟨profile{i}Reserve2_ok,profile{i}Reserve3_ok⟩,?_⟩\n"
        for i in range(len(entries))
    ) + "  simp\n\nend AntimagicTrees\n"
    LEAN.write_text(source)


def run(write):
    bare = Counter()
    table = []
    with_flags = 0
    for key in profiles():
        parity = sum(w for _,w in key)%2
        flags = {realize(key, ())[1], realize(key, (3, 3))[1]}
        assert flags == ({True} if parity else {False, True})
        with_flags += len(flags)
        base = find(capacity(key, ()))
        if base:
            bare[base[0]] += 1
        else:
            print("no core from parents and parity-forced auxiliary alone:", key)
        if max(w for _, w in key) >= 3:
            alternatives = {w: find(capacity(key, (w,w))) for w in (2,3)}
            assert all(alternatives.values()), key
            table.append((key, alternatives))
    print("realized normalized profiles:", len(list(profiles())))
    print("realized profiles distinguishing absence/presence of another odd parent:", with_flags)
    print("parent and forced auxiliary alone:", sum(bare.values()), "integer cores")
    print("branching parent profiles:", len(table))
    print("checked with two spare pairs and independently with two spare triples:",
          2*len(table), "profile/reserve combinations")
    if write:
        generate(table)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--generate", action="store_true")
    run(parser.parse_args().generate)
