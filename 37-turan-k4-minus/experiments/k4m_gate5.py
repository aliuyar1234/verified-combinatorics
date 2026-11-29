"""Prove the five-root lookup vanishes outside the eleven supported root types."""

import bz2
import json
from itertools import combinations
from pathlib import Path
from argparse import ArgumentParser
from k4m_verify import decode


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("cert", type=Path)
    p.add_argument("out", type=Path)
    args = p.parse_args()
    c = json.loads(args.cert.read_text())
    pub = json.loads(
        bz2.decompress((args.cert.parent / c["published_file"]).read_bytes())
    )
    pos = {
        e: 1 << i
        for i, e in enumerate(sorted(combinations(range(6), 3), key=lambda x: x[::-1]))
    }
    masks = []
    items = []
    fid = 0
    for kind, flags in zip(pub["types"], pub["flags"], strict=True):
        if kind[0] == "5":
            masks.append(sum(pos[e] for e in decode(kind)))
            for j, s in enumerate(flags, 1):
                items.append((sum(pos[e] for e in decode(s)), fid + j))
        fid += len(flags)
    items.sort()
    with args.out.open("w") as f:
        print("import TuranK4Minus.FactorData\nnamespace TuranK4Minus.Gate5", file=f)
        print(
            "def live (m : Nat) : Bool := ["
            + ", ".join(map(str, masks))
            + "].contains m",
            file=f,
        )
        print(
            """
private def Good (f : Nat → Nat) := ∀ m, live (m &&& 1023) = false → f m = 0
private abbrev Checked := {f : Nat → Nat // Good f}
private def leaf (key id : Nat) (on : live (key &&& 1023) = true) : Checked :=
  ⟨fun m => if m=key then id else 0, by
    intro m off; dsimp only; split
    · rename_i h; subst m; rw [on] at off; contradiction
    · rfl⟩
private def branch (pivot : Nat) (a b : Checked) : Checked :=
  ⟨fun m => if m<pivot then a.val m else b.val m, by
    intro m off; dsimp only; split
    · exact a.property m off
    · exact b.property m off⟩
""",
            file=f,
        )

        def emit(a, b):
            if b - a == 1:
                k, i = items[a]
                return f"(leaf {k} {i} (by decide))"
            mid = (a + b) // 2
            expr = f"(branch {items[mid][0]} {emit(a, mid)} {emit(mid, b)})"
            if b - a >= 16 and (b - a <= 32 or b - a >= 250):
                name = f"node{a}_{b}"
                print("private def", name, ": Checked :=", expr, file=f)
                return name
            return expr

        tree = emit(0, len(items))
        print(
            f"theorem inactive (m : Nat) (off : live (m &&& 1023) = false) : Factors.flag5 m = 0 :=\n  {tree}.property m off\nend TuranK4Minus.Gate5",
            file=f,
        )


if __name__ == "__main__":
    main()
