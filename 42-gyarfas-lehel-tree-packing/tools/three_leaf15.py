"""Certify all pairs of 15- and 13-vertex trees with at most three leaves."""

from tempfile import TemporaryDirectory

from order15 import array, join, module, moves_text
from search_order15 import Matcher
from tree_catalogue import catalogue, half, mask


def generate(trees, match):
    ids = {}
    names = []
    for k in (13, 15):
        leaves = [
            [a for a, row in enumerate(t) if row.bit_count() == 1] for t in trees[k]
        ]
        ids[k] = [i for i, ls in enumerate(leaves) if len(ls) <= 3]
        header = f"SpiderIds{k}"
        module(header, ["SpiderCheck"], f"def spiderIds{k} : List Nat := {ids[k]}\n")
        parts = []
        for off in range(0, len(leaves), 256):
            chunks = []
            body = ""
            for start in range(off, min(off + 256, len(leaves)), 16):
                vals = []
                for i in range(start, min(start + 16, len(leaves))):
                    ls = leaves[i][:4]
                    nbr = [trees[k][i][v].bit_length() - 1 for v in ls]
                    vals.append(sum(x << (4 * j) for j, x in enumerate(ls + nbr)))
                fn = f"gate{k}at{start}"
                body += f"private def words{k}_{start} : Array Nat := {array(map(str, vals))}\n"
                body += f"private theorem {fn} : Segment (SpiderGate {k} spiderIds{k}) {start} {len(vals)} := gateBlock _ words{k}_{start} (by decide +kernel)\n"
                chunks.append((len(vals), fn))
            n, proof = join(chunks)
            fn = f"gate{k}from{off}"
            body += f"theorem {fn} : Segment (SpiderGate {k} spiderIds{k}) {off} {n} := {proof}\n"
            name = f"SpiderGate{k}At{off}"
            module(
                name,
                [header] if off < 4 * 256 else [f"SpiderGate{k}At{off - 4 * 256}"],
                body,
            )
            names.append(name)
            parts.append((n, fn))
        body = f"theorem gate{k} (i : Fin (trees15 {k}).size) : SpiderGate {k} spiderIds{k} i := by\n  have h : Segment (SpiderGate {k} spiderIds{k}) 0 (trees15 {k}).size := {join(parts)[1]}\n  simpa only [Nat.zero_add] using h i\n"
        name = f"SpiderGate{k}"
        module(name, names, body)
        names = [name]
    top = [trees[15][i] for i in ids[15]]
    direct = match.batch(half(15), top, [half(13)])
    data = []
    for i, [w] in zip(ids[15], direct):
        row = []
        for j in ids[13]:
            if w[0]:
                m = moves_text(trees[15][i], [(0, *w)], [half(13)])[0]
                row.append(".direct " + m)
            else:
                r, up, down = match.three(trees[15][i], trees[13][j])
                m = moves_text(trees[15][i], [(0, *up)], [r])[0]
                v = moves_text(trees[13][j], down, [half(11)])[0]
                row.append(f".through {mask(r)} {m} {v}")
        data.append(array(row))
    body = f"private def bridges : Array (Array Bridge) := {array(data)}\n"
    body += """
private def bridge (i j : Nat) := bridges[spiderIds15.idxOf i]![spiderIds13.idxOf j]!

theorem spiderIdsPack {T : Family 15} (I : Input T trees15)
    (a : (I.id 15).val ∈ spiderIds15) (b : (I.id 13).val ∈ spiderIds13) : PacksIntoKn T := by
  have checked : spiderIds15.all (fun i => spiderIds13.all (fun j =>
    bridgeTest i j (bridge i j))) = true := by decide +kernel
  exact bridgeSound I _ (List.all_eq_true.mp (List.all_eq_true.mp checked _ a) _ b)

theorem threeLeafPair {T : Family 15} (ht : ∀ i, (T i).IsTree)
    (big : (T 14).leafCount ≤ 3) (smaller : (T 12).leafCount ≤ 3) : PacksIntoKn T := by
  obtain ⟨I⟩ := input15 ht
  have a := smallLeafId (I.id 15) (I.copy 14) (ht 14) (by decide) big (gate15 _)
  have b := smallLeafId (I.id 13) (I.copy 12) (ht 12) (by decide) smaller (gate13 _)
  exact spiderIdsPack I a b
"""
    module("ThreeLeaf15", ["Input15", *names], body)


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        generate(catalogue(15)[0], Matcher(directory, 12))
