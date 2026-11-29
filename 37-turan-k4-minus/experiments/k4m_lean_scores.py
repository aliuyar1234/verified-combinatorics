"""Pack externally computed Gram contributions for a separate Lean arithmetic check."""

import argparse
import json
from pathlib import Path
import numpy as np

parser = argparse.ArgumentParser()
for arg in ("hosts", "scores", "record", "out"):
    parser.add_argument(arg, type=Path)
args = parser.parse_args()
record = json.loads(args.record.read_text())
hosts = [
    int(v) for n, v in map(str.split, args.hosts.read_text().splitlines()) if n == "7"
]
scores = np.load(args.scores)
assert scores.shape == (len(hosts), 14)


def pack(values):
    assert all(0 <= v < 2**64 for v in values)
    return "0x" + format(sum(v << (64 * i) for i, v in enumerate(values)), "x")


def zigzag(x):
    return 2 * x if x >= 0 else -2 * x - 1


rows = [
    [h, h.bit_count()] + [zigzag(int(v)) for v in row] for h, row in zip(hosts, scores)
]
width = 32
with args.out.open("w") as f:
    print(
        """set_option maxRecDepth 16000
set_option maxHeartbeats 0

namespace TuranK4Minus.ScoreTable

/-- One batch contains the host mask, edge count, and 14 signed Gram sums,
packed column by column into 64-bit lanes. -/
""",
        file=f,
    )
    for i in range(0, len(rows), width):
        print(
            f"def batch{i // width} : Array Nat := #["
            + ", ".join(pack(col) for col in zip(*rows[i : i + width]))
            + "]",
            file=f,
        )
    print(
        "def batches : Array (Array Nat) := #["
        + ", ".join("batch" + str(i) for i in range((len(rows) + width - 1) // width))
        + "]",
        file=f,
    )
    print(
        "\ndef weights : Array Nat := #["
        + ", ".join(map(str, record["block_weights"]))
        + "]",
        file=f,
    )
    print("end TuranK4Minus.ScoreTable", file=f)
