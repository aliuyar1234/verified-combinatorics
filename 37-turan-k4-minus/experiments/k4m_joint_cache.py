"""Emit balanced integer tables and checked Gram identities for a fresh matrix certificate."""

import argparse
import bz2
import json
from pathlib import Path

from k4m_pack_gram import pack


def access(name, values, typename):
    lines = []

    def tree(a, b, depth):
        if b - a == 1:
            key = f"{name}Row{a}"
            lines.append(f"private def {key} : {typename} := {hex(values[a])}")
            return key
        mid = (a + b) // 2
        body = f"if i < {mid} then {tree(a, mid, depth + 1)} else {tree(mid, b, depth + 1)}"
        if depth % 4:
            return "(" + body + ")"
        key = f"{name}Part{a}_{b}"
        lines.append(f"private def {key} (i : Nat) := {body}")
        return key + " i"

    root = tree(0, len(values), 0)
    lines.append(f"private def {name} (i : Nat) := {root}")
    return lines


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("cert", type=Path)
    p.add_argument("out", type=Path)
    args = p.parse_args()
    args.out.mkdir(exist_ok=True, parents=True)
    c = json.loads(args.cert.read_text())
    F = json.loads(
        bz2.decompress((args.cert.parent / c["integer_factors_file"]).read_bytes())
    )
    for t, R in enumerate(F[:14]):
        d = len(R)
        columns = list(zip(*R, strict=True))
        rank = max((j + 1 for j, col in enumerate(columns) if any(col)), default=0)
        cols = list(map(pack, columns))
        bias = pack([2**143] * d)
        products = [
            bias + sum(a * b for a, b in zip(row, cols, strict=True)) for row in R
        ]
        assert max(abs(v) for row in R for v in row) < 2**59
        coef = [
            sum(
                (2 * x if x >= 0 else -2 * x - 1) << (60 * i) for i, x in enumerate(row)
            )
            for row in R
        ]
        code = [
            "import TuranK4Minus.JointSparseCache"
            if rank < d
            else "import TuranK4Minus.JointCache",
            f"namespace TuranK4Minus.JointCache.B{t}",
            "open GramCache",
            "set_option maxHeartbeats 0",
            "set_option maxRecDepth 4000",
        ]
        code.extend(access("coefficients", coef, "Nat"))
        if rank < d:
            if rank:
                code.extend(access("activeColumn", cols[:rank], "Int"))
                code.append(
                    f"private def column (i : Nat) : Int := if i < {rank} then activeColumn i else 0"
                )
            else:
                code.append("private def column (_ : Nat) : Int := 0")
        else:
            code.extend(access("column", cols, "Int"))
        code.extend(access("product", products, "Int"))
        code.append("def data : Data := ⟨coefficients,column,product⟩")
        code.append(
            f"private theorem cols : checkN {rank} (data.columnOK {d}) = true := by decide +kernel"
        )
        if rank < d:
            code.extend(
                [
                    f"private theorem fits : checkN {d} (data.rowFits {rank}) = true := by decide +kernel",
                    f"private theorem rows : checkN {d} (data.shortRowOK {d} {rank}) = true := by decide +kernel",
                    f"def checked : Checked {d} := data.sparseChecked {d} {rank} (by decide) (by decide) fits cols rows (by",
                    (
                        "  intro k hk; change column k = 0; simp [column,Nat.not_lt.mpr hk])"
                        if rank
                        else "  intro k hk; rfl)"
                    ),
                ]
            )
        else:
            code.extend(
                [
                    f"private theorem rows : checkN {d} (data.rowOK {d}) = true := by decide +kernel",
                    f"def checked : Checked {d} := ⟨data,data.valid {d} (by decide) cols rows⟩",
                ]
            )
        code.append(f"end TuranK4Minus.JointCache.B{t}")
        (args.out / f"B{t}.lean").write_text("\n".join(code) + "\n")


if __name__ == "__main__":
    main()
