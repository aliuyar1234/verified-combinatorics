"""Run the induced-subgraph search on one circulant per multiplier class."""

from pathlib import Path
import math
import subprocess
import sys

if __name__ == "__main__":
    log, rounds, solver = sys.argv[1:]
    seen = set()
    for line in Path(log).read_text().splitlines():
        if not line.startswith("witness 61 "):
            continue
        rows = list(map(int, line.split()[2:]))
        n = len(rows)
        key = min(
            sum(1 << (i * k % n) for i in range(n) if rows[0] >> i & 1)
            for k in range(1, n)
            if math.gcd(n, k) == 1
        )
        if key in seen:
            continue
        seen.add(key)
        print("circulant row 0", rows[0], flush=True)
        subprocess.run([solver, str(n), "prune", str(rows[0]), rounds], check=True)
