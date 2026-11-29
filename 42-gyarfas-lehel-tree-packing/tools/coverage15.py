"""Count the union of the checked shape pairs from the committed Lean tables."""

import ast
import math
import re
from pathlib import Path

OUT = Path(__file__).resolve().parents[1] / "lean/TreePacking/Certificates"


def coverage():
    text = (OUT / "Bank13.lean").read_text()
    masks = [int(b) or (1 << 1301) - 1 for b in re.findall(r"⟨\d+,\d+,(\d+)⟩", text)]
    result = {}
    for path in OUT.glob("Odd15At*.lean"):
        base = int(path.stem.removeprefix("Odd15At"))
        lookup = next(
            line
            for line in path.read_text().splitlines()
            if line.startswith("def movesAt")
        )
        rows = re.findall(r"\[(?:⟨\d+,\d+,\d+,\d+⟩(?:,⟨\d+,\d+,\d+,\d+⟩)*)?\]", lookup)
        for i, row in enumerate(rows, base):
            bits = 0
            for index in re.findall(r"⟨(\d+),", row):
                bits |= masks[int(index)]
            result[i] = bits
    assert sorted(result) == list(range(7741))
    return result


def class_ids(name, k):
    source = (OUT / f"{name}Ids{k}.lean").read_text()
    data = re.search(r"^def \w+ : List Nat := (\[.*\])$", source, re.M)
    return ast.literal_eval(data[1])


def main():
    rows = coverage()
    sizes = [1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159, 7741]
    per_pair = math.prod(sizes[:12]) * sizes[13]
    print("Main lookup:", sum(mask.bit_count() for mask in rows.values()), "pairs")
    for name in ["Spider", "Diam"]:
        allowed = sum(1 << j for j in class_ids(name, 13))
        added = 0
        for i in class_ids(name, 15):
            added += (allowed & ~rows[i]).bit_count()
            rows[i] |= allowed
        print(name, "supplement adds", added, "pairs")
    total = sum(mask.bit_count() for mask in rows.values())
    print("Union:", total, "of", sizes[12] * sizes[14], "pairs")
    print(
        "Complete largest-tree rows:",
        sum(mask.bit_count() == sizes[12] for mask in rows.values()),
    )
    print("Shape sequences:", per_pair * total, "of", math.prod(sizes))


if __name__ == "__main__":
    main()
