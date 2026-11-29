"""Compile the supported simultaneous root permutations for each five-root type."""

from itertools import permutations, combinations
from pathlib import Path
import argparse
import json
import bz2
from k4m_verify import decode


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("cert", type=Path)
    p.add_argument("out", type=Path)
    args = p.parse_args()
    c = json.loads(args.cert.read_text())
    data = json.loads(
        bz2.decompress((args.cert.parent / c["published_file"]).read_bytes())
    )
    root = list(sorted(combinations(range(5), 3), key=lambda t: t[::-1]))
    bits = {e: 1 << i for i, e in enumerate(root)}
    live = {
        sum(bits[e] for e in decode(s)) for s in data["types"] if s.startswith("5:")
    }
    ps = list(permutations(range(7)))
    ids = {p: i for i, p in enumerate(ps)}
    perms = [
        (i, ids[tuple(6 if v == 5 else 5 if v == 6 else v for v in order)], order)
        for i, order in enumerate(ps)
        if max(order[:5]) < 5
    ]
    with args.out.open("w") as f:
        print("namespace TuranK4Minus.ActiveData", file=f)
        names = []
        for mask in range(1024):
            hits = [
                (a, b)
                for a, b, order in perms
                if sum(
                    bits[tuple(sorted(order[v] for v in e))]
                    for j, e in enumerate(root)
                    if mask >> j & 1
                )
                in live
            ]
            if hits:
                n = f"row{mask}"
                print(
                    f"private def {n} : List (Nat × Nat) := ["
                    + ", ".join(f"({a},{b})" for a, b in hits)
                    + "]",
                    file=f,
                )
                names.append(n)
            else:
                names.append("[]")
        for i in range(0, 1024, 16):
            print(
                f"private def group{i // 16} : Array (List (Nat × Nat)) := #["
                + ", ".join(names[i : i + 16])
                + "]",
                file=f,
            )
        print(
            "private def groups := #["
            + ", ".join(f"group{i}" for i in range(64))
            + "]",
            file=f,
        )
        print(
            "def active (m : Nat) := ((groups[m/16]?.getD #[])[m%16]?).getD []\nend TuranK4Minus.ActiveData",
            file=f,
        )


if __name__ == "__main__":
    main()
