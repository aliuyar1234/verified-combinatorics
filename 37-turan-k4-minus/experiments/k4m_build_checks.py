"""Build the Lean certificate shards in bounded batches on a fresh checkout."""

import argparse
from pathlib import Path
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--jobs", type=int, default=6, help="number of shard targets per Lake call"
    )
    parser.add_argument("--lake", default="lake", help="Lake executable")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    lean = Path(__file__).resolve().parents[1] / "lean"
    for group in (
        "GramTables",
        "FastGram",
        "ActiveChecks7",
        "ClassChecks7",
        "ShapeChecks7",
        "JointTables",
        "StrongChecks7",
        "SixChecks7",
        "JointShapeChecks7",
    ):
        files = sorted(
            (lean / "TuranK4Minus" / group).glob("B*.lean"),
            key=lambda f: int(f.stem[1:]),
        )
        assert files, group
        for start in range(0, len(files), args.jobs):
            batch = files[start : start + args.jobs]
            modules = [f"TuranK4Minus.{group}.{f.stem}" for f in batch]
            subprocess.run([args.lake, "build", *modules], cwd=lean, check=True)
    subprocess.run([args.lake, "build"], cwd=lean, check=True)


if __name__ == "__main__":
    main()
