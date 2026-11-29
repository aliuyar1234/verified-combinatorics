"""Index long packed Gram rows with a branch tree for kernel evaluation."""

import argparse
from pathlib import Path
import re


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("tables", type=Path)
    p.add_argument("out", type=Path)
    a = p.parse_args()
    a.out.mkdir(exist_ok=True, parents=True)
    for t in range(3, 14):
        vals = re.findall(
            r"^private def packed\d+ : Int := (0x[\da-f]+)$",
            (a.tables / f"B{t}.lean").read_text(),
            re.M,
        )
        assert vals
        lines = [
            f"import TuranK4Minus.GramTables.B{t}",
            f"namespace TuranK4Minus.FastGram.B{t}",
            "open GramCache",
        ]

        def branch(lo, hi, depth):
            if hi - lo == 1:
                lines.append(f"private def row{lo} : Int := {vals[lo]}")
                return f"row{lo}"
            mid = (lo + hi) // 2
            expr = f"if i < {mid} then {branch(lo, mid, depth + 1)} else {branch(mid, hi, depth + 1)}"
            if depth % 3:
                return "(" + expr + ")"
            key = f"node{lo}_{hi}"
            lines.append(f"private def {key} (i : Nat) := {expr}")
            return key + " i"

        root = branch(0, len(vals), 0)
        lines.extend(
            [
                f"def packed (i : Nat) := {root}",
                "set_option maxHeartbeats 0",
                "set_option maxRecDepth 6000",
                f"private theorem rows : checkN {len(vals)} (fun i => packed i == GramCache.B{t}.table.packed i) = true := by decide +kernel",
                f"theorem eq_old (i : Nat) (hi : i < {len(vals)}) : packed i = GramCache.B{t}.table.packed i :=",
                "  beq_iff_eq.mp (checkN_spec rows i hi)",
                f"end TuranK4Minus.FastGram.B{t}",
            ]
        )
        (a.out / f"B{t}.lean").write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
