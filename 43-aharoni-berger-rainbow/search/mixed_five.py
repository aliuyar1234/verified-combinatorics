"""Extend a complete support_stage catalogue by one edge in one or two rows."""

import argparse
import itertools
import re
from collections import Counter
from pathlib import Path


def read_catalogue(path):
    lines = path.read_text().splitlines()
    if not lines:
        raise ValueError("empty catalogue")
    footer = re.fullmatch(r"stage 5 5 simple ([01]) orbits (\d+)", lines[-1])
    if not footer or int(footer[2]) != len(lines) - 1:
        raise ValueError("missing or inconsistent catalogue footer")
    simple = bool(int(footer[1]))
    families = []
    for i, line in enumerate(lines[:-1], 1):
        match = re.fullmatch(rf"orbit {i}:((?: \[(?:\d+,\d+ ){{5}}\]){{5}})", line)
        if not match:
            raise ValueError(f"malformed orbit {i}")
        family = tuple(tuple(tuple(map(int, e.split(","))) for e in row.split())
                       for row in re.findall(r"\[([^\]]+)\]", line))
        if any(len(set(shore)) != 5 for row in family for shore in zip(*row)):
            raise ValueError(f"row is not a matching in orbit {i}")
        if simple and len(set(itertools.chain(*family))) != 25:
            raise ValueError(f"shared edge in simple orbit {i}")
        for selection in itertools.product(*family):
            left, right = zip(*selection)
            if len(set(left)) == len(set(right)) == 5:
                raise ValueError(f"rainbow in input orbit {i}")
        families.append(family)
    return families, simple


def extend(family, color, simple):
    others = family[:color] + family[color + 1:]
    shores = [set(v) for v in zip(*itertools.chain(*family))]
    # A single new edge uses at most one previously unseen label per shore.
    available = [(shore | {max(shore) + 1}) - set(used)
                 for shore, used in zip(shores, zip(*family[color]))]
    candidates = set(itertools.product(*available))
    if simple:
        candidates.difference_update(*others)
    for selection in itertools.product(*others):
        if not candidates:
            break
        left, right = map(set, zip(*selection))
        if len(left) == len(right) == 4:
            candidates = {(x, y) for x, y in candidates if x in left or y in right}
    for edge in sorted(candidates):
        yield family[:color] + (family[color] + (edge,),) + family[color + 1:]


def canonical(family):
    # Make the unique long row diagonal. Its six edges can be named in
    # 6! ways. Independently permute all remaining vertices on each shore.
    long_row, = [r for r in family if len(r) == 6]
    short = [r for r in family if len(r) == 5]
    left, right = (set(s) for s in zip(*itertools.chain(*family)))
    extra_l = left - {x for x, _ in long_row}
    extra_r = right - {y for _, y in long_row}
    def codes():
        for order in itertools.permutations(long_row):
            ls, rs = zip(*order)
            for l in itertools.permutations(extra_l):
                xl = {x: i for i, x in enumerate(ls + l)}
                for r in itertools.permutations(extra_r):
                    yr = {y: j for j, y in enumerate(rs + r)}
                    yield tuple(sorted(tuple(sorted((xl[x], yr[y]) for x, y in row))
                                       for row in short))
    return min(codes())


def run(path):
    catalogue, simple = read_catalogue(path)
    classes = set()
    total = second = 0
    for family in catalogue:
        for c in range(5):
            for g in extend(family, c, simple):
                total += 1
                classes.add(canonical(g))
                # In any two-long obstruction, first restore the higher
                # numbered row of a common five-by-five truncation.
                for d in range(c):
                    second += sum(1 for _ in extend(g, d, simple))
    for i, rows in enumerate(sorted(classes), 1):
        print(f"orbit {i}: {rows}")
    multiplicity = Counter(max(Counter(itertools.chain(*rows)).values()) for rows in classes)
    print(f"input {len(catalogue)} simple {int(simple)} one-long presentations {total}"
          f" orbits {len(classes)} second-long presentations {second}")
    print("short-color maximum edge multiplicity:", sorted(multiplicity.items()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("catalogue", type=Path)
    run(parser.parse_args().catalogue)
