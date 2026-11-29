"""Generate the integer factor replacements and degree multiplier for Lean."""

import argparse
from itertools import combinations, permutations
from pathlib import Path
import json


def signed(x):
    return 2 * x if x >= 0 else -2 * x - 1


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("certificate", type=Path)
    p.add_argument("output", type=Path)
    args = p.parse_args()
    cert = json.loads(args.certificate.read_text())
    assert cert["factor_denominator"] == cert["weight_denominator"] == 10**15
    assert cert["block_weights"] == [10**15] * 14
    assert cert["p"] == 28688848221 and cert["q"] == 10**11

    def array(name, values):
        return f"def {name} : Array Nat := #[" + ", ".join(map(str, values)) + "]\n"

    bits = sorted(combinations(range(5), 3), key=lambda t: t[::-1])
    weights = [0] * 1024
    for row in cert["root_rows"]:
        assert row["kind"] == "degrees"
        mask = row["colex_mask"]
        for tail in permutations(range(2, 5)):
            order = (0, 1) + tail
            image = sum(
                1 << bits.index(tuple(sorted(order[v] for v in e)))
                for j, e in enumerate(bits)
                if mask >> j & 1
            )
            assert weights[image] in (0, row["weight"])
            weights[image] = row["weight"]
    out = ["namespace TuranK4Minus.DegreeData\n"]
    keys = []
    packed = []
    for t, block in enumerate(cert["replace_columns"]):
        assert block["block"] == t and len(block["indices"]) == 5
        keys.append(sum((j + 1) << (9 * i) for i, j in enumerate(block["indices"])))
        for row in block["rows"]:
            digits = [signed(x) for x in row]
            assert len(digits) == 5 and max(digits) < 2**60
            packed.append(hex(sum(v << (60 * i) for i, v in enumerate(digits))))
    out.append(array("columnKeys", keys))
    # Split large literals to keep elaboration depth bounded.
    for i in range(0, len(packed), 32):
        out.append("private " + array(f"batch{i // 32}", packed[i : i + 32]))
    out.append(
        "private def batches : Array (Array Nat) := #["
        + ", ".join(f"batch{i}" for i in range((len(packed) + 31) // 32))
        + "]\n"
    )
    out.append(
        "def coefficients (i : Nat) := (batches[i/32]?.getD #[])[i%32]?.getD 0\n"
    )
    for i in range(0, 1024, 32):
        out.append(
            f"private def degree{i // 32} : Nat := "
            + hex(sum(signed(x) << (64 * j) for j, x in enumerate(weights[i : i + 32])))
            + "\n"
        )
    assert max(map(signed, weights)) < 2**64
    out.append(array("degreeChunks", [f"degree{i}" for i in range(32)]))
    out.append(f"def maxWeight : Nat := {max(map(abs, weights))}\n")
    out.append("end TuranK4Minus.DegreeData\n")
    args.output.write_text("".join(out))


if __name__ == "__main__":
    main()
