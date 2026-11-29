"""Generate lookup rows for the kernel-checked integer Gram product."""

import argparse
import bz2
import json
from pathlib import Path

from k4m_verify import factor_integer


def pack(values):
    word = 0
    for x in values:
        word = (word << 144) + x
    return word


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("cert", type=Path)
    p.add_argument("out", type=Path)
    p.add_argument("blocks", nargs="*", type=int)
    args = p.parse_args()
    cert = json.loads(args.cert.read_text())
    published = json.loads(
        bz2.decompress((args.cert.parent / cert["published_file"]).read_bytes())
    )
    # The lookup stores a biased base-2^144 digit per Gram entry.
    args.out.mkdir(exist_ok=True, parents=True)
    for spec in cert["replace_columns"]:
        t = spec["block"]
        if args.blocks and t not in args.blocks:
            continue
        R = [
            [factor_integer(x, cert["factor_denominator"]) for x in row]
            for row in published["r_matrices"][t]
        ]
        for row, new in zip(R, spec["rows"], strict=True):
            for j, x in zip(spec["indices"], new, strict=True):
                row[j] = x
        d = len(R)
        # Linearity of the Horner encoding computes a whole Gram row at once.
        cols = [pack(col) for col in zip(*R, strict=True)]
        bias = pack([1 << 143] * d)
        words = [bias + sum(x * y for x, y in zip(row, cols, strict=True)) for row in R]
        lines = [
            "import TuranK4Minus.GramCache",
            f"namespace TuranK4Minus.GramCache.B{t}",
            "set_option maxHeartbeats 0",
            "set_option maxRecDepth 4000",
        ]
        for name, seq in [("col", cols), ("packed", words)]:
            for i, x in enumerate(seq):
                lines.append(f"private def {name}{i} : Int := {hex(x)}")
            lines.append(
                f"private def {name}Values : Array Int := #["
                + ", ".join(f"{name}{i}" for i in range(d))
                + "]"
            )
        lines.append(
            f"def table : Table {t} := ⟨fun k => colValues[k]?.getD 0, fun i => packedValues[i]?.getD 0⟩"
        )
        for pred in ("columnOK", "rowOK"):
            lines.append(
                f"private theorem {pred}_all : checkN {d} ({pred} {t} table) = true := by decide +kernel"
            )
        lines.extend(
            [
                f"theorem entry (i j : Nat) (hi : i < {d}) (hj : j < {d}) :",
                f"    PackedDot.digit (table.packed i) {d} j = FlagBound.s (List.range {d})",
                f"    (fun k => coefficient {t} i k * coefficient {t} j k) :=",
                f"  sound {t} table (by decide) (checkN_spec columnOK_all) (checkN_spec rowOK_all) i j hi hj",
                f"end TuranK4Minus.GramCache.B{t}",
            ]
        )
        (args.out / f"B{t}.lean").write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
