"""Emit a self-contained Lean kernel timing probe for the seven-vertex certificate.

This verifies integer Gram products and scores a selected concrete host; it is
not a proof of transfer to all finite graphs. Its data are regenerated from the
checked compressed certificate, so no numerical-inference oracle is needed.
"""

from pathlib import Path
from itertools import permutations
import argparse
import gzip
import json
from sdp_check_plain import flag_indices, positions, project


def matrix(rows):
    w = max(abs(x).bit_length() for row in rows for x in row) + 1
    words = [
        sum((x + (1 << (w - 1))) << (w * j) for j, x in enumerate(row)) for row in rows
    ]
    return f"⟨{w}, #[" + ",\n".join(map(hex, words)) + "]⟩"


def packed(xs, w):
    return hex(sum(x << (w * i) for i, x in enumerate(xs)))


def emit(output, host, limit, block):
    if not (0 <= host < 2**21 and 1 <= limit <= 5040 and 0 <= block < 21):
        raise ValueError("host, permutation count or block is outside its range")
    cert = json.load(gzip.open(Path(__file__).with_name("sdp_plain7.json.gz")))
    factors = iter(cert["factors"])
    blocks = []
    gvals = []
    metas = {}
    for t in (1, 3, 5):
        dims, ids = flag_indices(t, (7 + t) // 2)
        m = (1 << (t * (t - 1) // 2)) - 1
        bytype = {}
        for pat, d in dims.items():
            bytype[pat] = len(blocks)
            cols = list(zip(*next(factors)))
            gram = [[sum(a * b for a, b in zip(c, e)) for e in cols] for c in cols]
            blocks.append(
                f"⟨{len(cols)}, {len(cols[0])}, {matrix(cols)}, {matrix(gram)}⟩"
            )
            gvals.append(gram)
        metas[t] = [
            0 if j < 0 else 1 + 128 * bytype[g & m] + j for g, j in enumerate(ids)
        ]
    source = [
        "import InducibilityP4.SevenGram",
        "namespace InducibilityP4.SevenProbe",
        "open Seven",
    ]
    for i, b in enumerate(blocks):
        source.append(f"def b{i} : SquareData := {b}")
    source.append(
        "def data : Array SquareData := #["
        + ",".join("b" + str(i) for i in range(len(blocks)))
        + "]"
    )

    def table(name, xs, w):
        source.append(
            f"def {name}Page : Array Nat := #["
            + ",\n".join(packed(xs[i : i + 32], w) for i in range(0, len(xs), 32))
            + "]"
        )
        source.append(
            f"def {name} (i : Nat) : Nat := (({name}Page[i / 32]?.getD 0) >>> ({w}*(i%32))) % {1 << w}"
        )

    for t, ids in metas.items():
        table(f"tag{t}", ids, 12)
    perms = list(permutations(range(7)))[:limit]
    masks = [project(host, positions(p)) for p in perms]
    # Store the edge-index permutation used on each labelled host.
    for name, tab in [
        ("perm", perms),
        ("islot", [tuple(b.bit_length() - 1 for b in positions(p)) for p in perms]),
    ]:
        w = 3 if name == "perm" else 5
        table(name, [int(packed(x, w), 16) for x in tab], len(tab[0]) * w)
    pages = (limit + 63) // 64
    slot_orders = [tuple(bit.bit_length() - 1 for bit in positions(p)) for p in perms]
    edge_pages = []
    for src in range(21):
        words = [1 << order.index(src) for order in slot_orders]
        edge_pages.append(
            "#["
            + ",\n".join(packed(words[i : i + 64], 21) for i in range(0, limit, 64))
            + "]"
        )
    source.append("def edges : Array (Array Nat) := #[" + ", \n".join(edge_pages) + "]")
    source += ["end InducibilityP4.SevenProbe"]
    (output / "SevenProbeData.lean").write_text("\n".join(source) + "\n")
    s = [
        "import SevenProbeData",
        "namespace InducibilityP4.SevenProbe",
        "set_option maxRecDepth 1000000",
        "set_option maxHeartbeats 0",
    ]
    s += [
        "def product (a b : Nat) : Int := if a=0 then 0 else ((data[(a-1)/128]?.getD b0).gram.entry ((a-1)%128) ((b-1)%128))"
    ]

    def sh(mask, sel):
        return sum(((mask >> u) & 1) << k for k, u in enumerate(sel))

    def lift(k, vs):
        return [b.bit_length() - 1 for b in positions(vs)]

    def expr(sel):
        terms = []
        i = 0
        while i < len(sel):
            j = i + 1
            while j < len(sel) and sel[j] == sel[j - 1] + 1:
                j += 1
            terms.append(f"(((h >>> {sel[i]}) % {1 << (j - i)}) <<< {i})")
            i = j
        return " + ".join(terms)

    for t in (1, 3, 5):
        k = (7 + t) // 2
        sel = lift(k, list(range(t)) + list(range(k, 7)))
        s.append(f"def right{t} (h : Nat) : Nat := " + expr(sel))

    def term(h):
        d = 0
        for t in (1, 3, 5):
            k = (7 + t) // 2
            sel = lift(k, list(range(t)) + list(range(k, 7)))
            ids = metas[t]
            a = ids[h % (1 << len(sel))]
            b = ids[sh(h, sel)]
            if a:
                d += gvals[(a - 1) // 128][(a - 1) % 128][(b - 1) % 128]
        return d

    s += [
        "def value (h : Nat) : Int := "
        + " + ".join(
            f"product (tag{t} (h % {len(ids)})) (tag{t} (right{t} h))"
            for t, ids in metas.items()
        )
    ]
    s += [
        "def relabel (g i : Nat) : Nat :=\n  let slots := islot i\n  "
        + " + ".join(
            f"(((g >>> ((slots >>> {5 * k}) % 32)) % 2) <<< {k})" for k in range(21)
        )
    ]
    # Path edges 01, 12 and 23 have colex mask 1+4+32.
    s += ["def indicator (h : Nat) : Int := if h % 64 = 37 then 1 else 0"]
    full = (1 << 21) - 1
    s += [
        "def contribution (m i : Nat) : Int :=\n  let h := relabel m i\n  5040 * (value h + value (2097151 ^^^ h)) + 12 * 10^20 * indicator h"
    ]
    answer = sum(
        5040 * (term(h) + term(h ^ full)) + 12 * 10**20 * (h % 64 == 37) for h in masks
    )
    fast = s + [
        "def page (h pg : Nat) : Nat := "
        + " + ".join(
            f"(if h.testBit {i} then ((edges[{i}]?.getD #[])[pg]?.getD 0) else 0)"
            for i in range(21)
        ),
        "def localScore (h : Nat) : Int := 5040 * (value h + value (2097151 ^^^ h)) + 12 * 10^20 * indicator h",
        "def chunk : Nat → Nat → Int\n  | 0, _ => 0\n  | n+1, bits => localScore (bits % 2097152) + chunk n (bits >>> 21)",
        f"example : ((List.range {pages}).map (fun pg => chunk (min 64 ({limit} - 64*pg)) (page {host} pg))).sum = {answer} := by decide",
        "end InducibilityP4.SevenProbe",
    ]
    (output / "SevenProbePacked.lean").write_text("\n".join(fast) + "\n")
    s += [
        f"example : ((List.range {limit}).map (contribution {host})).sum = {answer} := by decide",
        "end InducibilityP4.SevenProbe",
    ]
    (output / "SevenProbeHost.lean").write_text("\n".join(s) + "\n")
    (output / "SevenProbeGram.lean").write_text(
        f"import SevenProbeData\nopen InducibilityP4.SevenProbe\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nexample : ∀ i j : Fin b{block}.flags, b{block}.entryTest i j = true := by decide\n"
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--host", type=int, default=35616)
    p.add_argument("--permutations", type=int, default=5040)
    p.add_argument("--block", type=int, default=1)
    args = p.parse_args()
    args.output.mkdir(exist_ok=True, parents=True)
    emit(args.output, args.host, args.permutations, args.block)
