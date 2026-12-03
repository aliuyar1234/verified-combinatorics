"""Emit the seven-vertex host computation using unordered root/arm partitions.

Each table entry averages the Gram over its root automorphisms; for a
self-complementary type its complement is included as well. The source checks
explicit signed host totals, and is a timing probe for the Lean kernel.
"""

from itertools import combinations, permutations
from pathlib import Path
import argparse
import gzip
import json
from math import factorial
from lean_seven_probe import matrix, packed
from sdp_check_plain import all_hosts, flag_indices, path_count, positions, project


def materials():
    cert = json.load(gzip.open(Path(__file__).with_name("sdp_plain7.json.gz")))
    factors = iter(cert["factors"])
    gram = []
    blocks = []
    maps = {}
    partitions = {}
    for t in (1, 3, 5):
        k = (7 + t) // 2
        dims, ids = flag_indices(t, k)
        rb = t * (t - 1) // 2
        rm = (1 << rb) - 1
        fm = len(ids) - 1
        orders = [
            (p, positions(p), positions(p + tuple(range(t, k))))
            for p in permutations(range(t))
        ]
        meta = {}
        canonical = {}
        for pat, d in dims.items():
            index = len(gram)
            meta[pat] = index
            cols = list(zip(*next(factors)))
            raw = [[sum(x * y for x, y in zip(a, b)) for b in cols] for a in cols]
            reps = [None] * d
            for h in range(pat, len(ids), rm + 1):
                reps[ids[h]] = h
            group = [
                [ids[project(h, po) ^ flip] for h in reps]
                for _, ro, po in orders
                for flip in (0, fm)
                if project(pat, ro) ^ (flip & rm) == pat
            ]
            blocks.append((cols, group))
            gram.append(
                [
                    [sum(raw[g[i]][g[j]] for g in group) for j in range(d)]
                    for i in range(d)
                ]
            )
        for root in range(rm + 1):
            for _, ro, po in orders:
                for flip in (0, fm):
                    target = project(root, ro) ^ (flip & rm)
                    if target in meta:
                        canonical[root] = (meta[target], po, flip)
                        break
                if root in canonical:
                    break
        tab = []
        for h in range(len(ids)):
            index, po, flip = canonical[h & rm]
            fid = ids[project(h, po) ^ flip]
            assert fid >= 0
            tab.append(128 * index + fid)
        maps[t] = tab
        subsets = []
        for roots in combinations(range(7), t):
            rest = tuple(i for i in range(7) if i not in roots)
            for left in combinations(rest, k - t):
                if rest[0] not in left:
                    continue
                right = tuple(i for i in rest if i not in left)
                subsets.append((positions(roots + left), positions(roots + right)))
        partitions[t] = subsets
    return blocks, gram, maps, partitions


def generate(output, host, all_classes):
    blocks, gram, maps, partitions = materials()
    data = [
        "import InducibilityP4.SevenGram",
        "namespace InducibilityP4.SevenPartitionProbe",
        "open Seven",
        "def matrices : Array PackedMatrix := #[\n"
        + ",\n".join(matrix(g) for g in gram)
        + "]",
    ]
    for t, tab in maps.items():
        data.append(
            f"def tag{t}page : Array Nat := #["
            + ",\n".join(packed(tab[i : i + 32], 12) for i in range(0, len(tab), 32))
            + "]"
        )
        data.append(
            f"def tag{t} (i : Nat) : Nat := ((tag{t}page[i / 32]?.getD 0) >>> (12*(i%32))) % 4096"
        )
    data += ["end InducibilityP4.SevenPartitionProbe"]
    (output / "SevenPartitionData.lean").write_text("\n".join(data) + "\n")
    s = [
        "import SevenPartitionData",
        "namespace InducibilityP4.SevenPartitionProbe",
        "set_option maxRecDepth 1000000",
        "set_option maxHeartbeats 0",
        "def term (a b : Nat) : Int := (matrices[a/128]?.getD ⟨0,#[]⟩).entry (a%128) (b%128)",
    ]

    # Specialize adjacent bit slices at generation time; the operands are still read directly from h in Lean.
    def bits(pos):
        sel = [x.bit_length() - 1 for x in pos]
        terms = []
        i = 0
        while i < len(sel):
            j = i + 1
            while j < len(sel) and sel[j] == sel[j - 1] + 1:
                j += 1
            terms.append(f"(((h >>> {sel[i]}) % {1 << (j - i)}) <<< {i})")
            i = j
        return "(" + " + ".join(terms) + ")"

    for t, parts in partitions.items():
        terms = [
            "term (tag"
            + str(t)
            + " "
            + bits(left_positions)
            + ") (tag"
            + str(t)
            + " "
            + bits(right_positions)
            + ")"
            for left_positions, right_positions in parts
        ]
        # Each term is an unordered partition, so both arm orders occur.
        r = (7 - t) // 2
        s.append(
            f"def arm{t} (h : Nat) : Int := {2 * factorial(r) ** 2} * (\n  "
            + " +\n  ".join(terms)
            + ")"
        )
    conf = [bits(positions(v)) for v in combinations(range(7), 4)]
    valid = [g for g in range(64) if path_count(g) == 1]
    s.append(f"def path (h : Nat) : Nat := if {valid}.contains h then 1 else 0")
    s += [
        "def paths (h : Nat) : Nat := " + " + ".join("path " + x for x in conf),
        "def value (h : Nat) : Int := (10^20 : Int) * paths h + 35 * (arm1 h + arm3 h + arm5 h)",
        "end InducibilityP4.SevenPartitionProbe",
    ]
    (output / "SevenPartitionEval.lean").write_text("\n".join(s) + "\n")

    def score(h):
        v = 10**20 * path_count(h)
        for t, parts in partitions.items():
            m = maps[t]
            subtotal = 0
            for left, right in parts:
                i = m[project(h, left)]
                j = m[project(h, right)]
                assert i // 128 == j // 128
                subtotal += gram[i // 128][i % 128][j % 128]
            v += 35 * 2 * factorial((7 - t) // 2) ** 2 * subtotal
        return v

    hosts = all_hosts() if all_classes else [host]
    results = [score(h) for h in hosts]
    proven_upper = 64551166987196613 * 35 * 10**20 // 312500000000000000
    if max(results) > proven_upper or all_classes and max(results) != proven_upper:
        raise ValueError("unexpected certificate upper bound")
    header = "import SevenPartitionEval\nopen InducibilityP4.SevenPartitionProbe\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n"
    for i in range(0, len(hosts), 12):
        (output / f"SevenPartitionHosts{i:03d}.lean").write_text(
            header
            + "\n".join(
                f"example : value {h} = {v} := by decide +kernel"
                for h, v in zip(hosts[i : i + 12], results[i : i + 12])
            )
            + "\n"
        )
    print("checked totals generated for", len(hosts), "hosts, maximum", max(results))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--host", type=int, default=35616)
    p.add_argument("--all", action="store_true")
    a = p.parse_args()
    a.output.mkdir(parents=True, exist_ok=True)
    generate(a.output, a.host, a.all)
