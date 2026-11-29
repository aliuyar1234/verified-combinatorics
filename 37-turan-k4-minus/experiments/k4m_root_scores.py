"""Pack the two extra root columns and the winning block weights for Lean."""

from pathlib import Path
import argparse
import json
import numpy as np
import scipy.sparse as sp

parser = argparse.ArgumentParser()
for tag in ("tables", "record", "out"):
    parser.add_argument(tag, type=Path)
args = parser.parse_args()
cert = json.loads(args.record.read_text())
constant = np.zeros(8157, dtype=np.int64)
slope = constant.copy()
for row in cert["root_rows"]:
    kind = row["kind"]
    name = {"floor": "degreefloor", "degrees": "degrees", "local11-2": "local11-2"}[
        kind
    ]
    keys = np.loadtxt(args.tables / (name + ".labels"), dtype=int).tolist()
    i = keys.index(row["colex_mask"])

    def col(tag):
        return (
            sp.load_npz(args.tables / (tag + ".npz"))
            .getcol(i)
            .toarray()
            .ravel()
            .astype(np.int64)
        )

    constant += col(name) * row["weight"]
    if kind == "floor":
        slope += col("degreeweight") * row["weight"]


def pack(v):
    assert all(0 <= x < 2**64 for x in v)
    return hex(sum(int(x) << (64 * i) for i, x in enumerate(v)))


with args.out.open("w") as f:
    print("set_option maxRecDepth 16000\nnamespace TuranK4Minus.RootScores", file=f)
    for j in range(0, 8157, 32):
        c = [2 * int(x) if x >= 0 else -2 * int(x) - 1 for x in constant[j : j + 32]]
        print(
            f"def rootBatch{j // 32} : Nat × Nat := ({pack(c)}, {pack(slope[j : j + 32])})",
            file=f,
        )
    print(
        "def batches : Array (Nat × Nat) := #["
        + ",".join(f"rootBatch{i}" for i in range(255))
        + "]",
        file=f,
    )
    print(
        "def weights : Array Nat := #["
        + ",".join(map(str, cert["block_weights"]))
        + "]",
        file=f,
    )
    print(f"def weightScale : Nat := {cert['weight_denominator']}", file=f)
    print("end TuranK4Minus.RootScores", file=f)
