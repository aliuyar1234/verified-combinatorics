"""Build a balanced lookup for the small tables repeatedly read by every host."""

import argparse
from pathlib import Path
import re


def unpack(path, name, width, group, count):
    chunks = [
        int(x, 16)
        for x in re.findall(
            rf"^private def {name}\d+ : Nat := (0x[\da-f]+)$", path.read_text(), re.M
        )
    ]
    return [
        (chunks[i // group] >> (width * (i % group))) % 2**width for i in range(count)
    ]


def emit(f, name, items, width, group=8):
    words = [
        sum(v << (width * j) for j, v in enumerate(items[i : i + group]))
        for i in range(0, len(items), group)
    ]

    def branch(a, b, depth):
        if b == a + 1:
            return hex(words[a])
        m = (a + b) // 2
        expr = f"if i < {group * m} then {branch(a, m, depth + 1)} else {branch(m, b, depth + 1)}"
        if depth % 4:
            return "(" + expr + ")"
        label = f"{name}Tree{a}_{b}"
        print(f"private def {label} (i : Nat) := {expr}", file=f)
        return label + " i"

    root = branch(0, len(words), 0)
    print(
        f"def {name} (i : Nat) := (({root}) >>> ({width}*(i%{group}))) &&& {hex(2**width - 1)}",
        file=f,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("routes", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    with args.output.open("w") as f:
        print("namespace TuranK4Minus.FastRouteData", file=f)
        for r in (1, 3, 5):
            data = unpack(args.routes / "RouteData.lean", f"class{r}", 7, 32, 5040)
            emit(f, f"class{r}", data, 7, 16)
        for name, n in (("One", 15), ("Three", 1106), ("Degree", 150)):
            path = args.routes / (name + "Shapes.lean")
            for field, width, group in (("mask", 35, 32), ("score", 160, 16)):
                data = unpack(path, field, width, group, n)
                emit(f, field + name, data, width)
        print("end TuranK4Minus.FastRouteData", file=f)


if __name__ == "__main__":
    main()
