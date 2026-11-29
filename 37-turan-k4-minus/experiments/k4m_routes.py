"""Compile canonical pairs of flags and orientation witnesses for all host splits."""

import argparse
import bz2
from collections import defaultdict
from itertools import combinations, permutations
import json
from pathlib import Path
import numpy as np
from k4m_verify import compile_blocks, BIT, factor_integer

P = list(permutations(range(7)))
ID = {p: i for i, p in enumerate(P)}
inv = [tuple(p.index(a) for a in range(7)) for p in P]
triples = sorted(combinations(range(7), 3), key=lambda x: x[::-1])
bit = {t: 1 << i for i, t in enumerate(triples)}


def ext(m):
    return sum((m >> i & 1) << (41 * i) for i in range(35))


def zig(v):
    return 2 * v if v >= 0 else -2 * v - 1


def packed_def(f, name, values, width, group=32):
    leaves = []
    for i in range(0, len(values), group):
        chunk = list(map(int, values[i : i + group]))
        assert min(chunk) >= 0 and max(chunk).bit_length() <= width
        leaves.append(f"{name}{i // group}")
        val = sum(x << (width * j) for j, x in enumerate(chunk))
        print("private def", leaves[-1], ": Nat :=", hex(val), file=f)
    if Path(f.name).stem not in {"FiveShapes", "HostRoutes"}:
        print(
            f"private def {name}Data : Array Nat := #[" + ", ".join(leaves) + "]",
            file=f,
        )
        print(
            f"def {name} (i : Nat) := (({name}Data[i/{group}]?.getD 0) >>> ({width}*(i%{group}))) &&& {2**width - 1}",
            file=f,
        )
        return
    if len(leaves) <= 160:
        print(
            f"private def {name}Data : Array Nat := #[" + ", ".join(leaves) + "]",
            file=f,
        )
        top = f"({name}Data[i/{group}]?.getD 0)"
    else:

        def tree(a, b, depth):
            if a + 1 == b:
                return leaves[a]
            mid = (a + b) // 2
            body = f"if i < {mid * group} then {tree(a, mid, depth + 1)} else {tree(mid, b, depth + 1)}"
            if depth % 4:
                return "(" + body + ")"
            label = f"{name}Node{a}_{b}"
            print(f"private def {label} (i : Nat) := {body}", file=f)
            return label + " i"

        top = tree(0, len(leaves), 0)
    if group == 1:
        print(f"def {name} (i : Nat) := {top}", file=f)
    else:
        print(
            f"def {name} (i : Nat) := (({top}) >>> ({width}*(i%{group}))) &&& {hex(2**width - 1)}",
            file=f,
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ["cert", "images", "out"]:
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    args.out.mkdir(exist_ok=True, parents=True)
    C = json.loads(args.cert.read_text())
    raw = json.loads(
        bz2.decompress((args.cert.parent / C["published_file"]).read_bytes())
    )
    entries = compile_blocks(raw, C["factor_denominator"])
    grams = []
    for t, spec in enumerate(C["replace_columns"]):
        _, _, Q, _ = entries[t]
        old = [
            [factor_integer(row[j], C["factor_denominator"]) for j in spec["indices"]]
            for row in raw["r_matrices"][t]
        ]
        new = spec["rows"]
        grams.append(
            [
                [
                    x
                    + sum(
                        a * b - c * d
                        for a, b, c, d in zip(new[i], new[j], old[i], old[j])
                    )
                    for j, x in enumerate(row)
                ]
                for i, row in enumerate(Q)
            ]
        )
    images = np.memmap(args.images, mode="r", dtype=np.uint64).reshape(-1, 5040)
    assert len(images) == 8157
    # All published flag lookups use local colex bit indices below.
    look = {}
    for r, t, Q, lookup in entries:
        for m, i in lookup.items():
            key = sum(b for edge, b in bit.items() if m & BIT[edge])
            look[r, key] = (t, i)
    p, q, W = C["p"], C["q"], C["factor_denominator"]
    assert (
        C["block_weights"] == [C["weight_denominator"]] * 14
        and C["weight_denominator"] == W
    )
    total = [0] * 8157
    words = []
    route_file = (args.out / "RouteData.lean").open("w")
    print(
        "import TuranK4Minus.Components\nnamespace TuranK4Minus.RouteData\nopen Layout7 Components\n",
        file=route_file,
    )
    for family, part in [(1, "one"), (3, "three"), (5, "five"), (5, "degree")]:
        r = family
        k = (7 + r) // 2
        swap = tuple(range(r)) + tuple(range(k, 7)) + tuple(range(r, k))
        groups = defaultdict(list)
        for j, order in enumerate(inv):
            root = tuple(sorted(order[:r]))
            a, b = sorted([tuple(sorted(order[r:k])), tuple(sorted(order[k:]))])
            groups[root + a + b].append(j)
        bases = sorted(groups)
        mask = sum(
            b
            for edge, b in bit.items()
            if max(edge) < k or all(v < r or v >= k for v in edge)
        )
        if part == "degree":
            mask = 1023 | sum(bit[i, 5, 6] for i in range(5))
        shapes = []
        positions = {}
        rows = np.zeros((8157, len(bases)), dtype=np.int64)
        cls = [0] * 5040
        for g, layout in enumerate(bases):
            idx = np.array(groups[layout])
            for j in idx:
                cls[j] = g
            projected = np.asarray(images[:, idx]) & mask
            col = np.argmin(projected, axis=1)
            for i, (m, v) in enumerate(
                zip(projected[np.arange(len(images)), col], idx[col])
            ):
                m = int(m)
                if m not in positions:
                    positions[m] = len(shapes)
                    shapes.append(m)
                rows[i, g] = (positions[m] << 13) + int(v)
        canonical = groups[tuple(range(7))]

        def compose(j):
            return ID[tuple(swap[v] for v in P[j])]

        refs = [(j, compose(j)) for j in canonical]
        # Numeric lookups for each fixed subgroup, transformed from five bit chunks.
        shape = np.array(shapes, dtype=np.uint64)

        def project(perms):
            result = np.zeros((len(shape), len(perms)), dtype=np.uint64)
            for shift in range(0, 35, 8):
                small = triples[shift : shift + 8]
                table = np.zeros((1 << len(small), len(perms)), dtype=np.uint64)
                for j, e in enumerate(small):
                    bits = np.array(
                        [bit[tuple(sorted(P[g][v] for v in e))] for g in perms],
                        dtype=np.uint64,
                    )
                    table[1 << j : 2 << j] = table[: 1 << j] | bits
                result |= table[(shape >> shift) & ((1 << len(small)) - 1)]
            return result

        A = project(canonical)
        B = project([y for _, y in refs]) if part != "degree" else None
        prefix = (1 << len(list(combinations(range(k), 3)))) - 1
        scores = []
        if part == "degree":
            weights = {}
            for s in C["root_rows"]:
                for tail in permutations((2, 3, 4)):
                    z = (0, 1) + tail
                    m = sum(
                        bit[tuple(sorted(z[v] for v in e))]
                        for i, e in enumerate(triples[:10])
                        if s["colex_mask"] >> i & 1
                    )
                    weights[m] = s["weight"]
            for aa in A:
                scores.append(
                    q
                    * W
                    * sum(
                        weights.get(z & 1023, 0)
                        * (bool(z & bit[0, 5, 6]) - bool(z & bit[1, 5, 6]))
                        for z in map(int, aa)
                    )
                )
        else:
            for a, b in zip(A, B):
                score = 0
                for x, y in zip(map(int, a), map(int, b)):
                    left = look.get((r, x & prefix))
                    right = look.get((r, y & prefix))
                    if left:
                        t, i = left
                        tt, j = right
                        assert t == tt
                        score += q * grams[t][i][j]
                    else:
                        assert right is None
                    if part == "three":
                        score += (q * (x & 1) - p) * W**2
                scores.append(score)
        for i, row in enumerate(rows):
            total[i] += sum(scores[int(w) >> 13] for w in row)
        if part != "degree":
            print(
                f"def bases{r} : Array Layout := #["
                + ", ".join("[" + ",".join(map(str, layout)) + "]" for layout in bases)
                + "]",
                file=route_file,
            )
            packed_def(route_file, f"class{r}", cls, 7)
            print(
                f"def refs{r} : List (Layout × Nat × Nat) := ["
                + ",\n".join(
                    "([" + ",".join(map(str, inv[j])) + f"],{j},{s})" for j, s in refs
                )
                + "]",
                file=route_file,
            )
        with (args.out / (part.capitalize() + "Shapes.lean")).open("w") as f:
            print(
                "set_option maxRecDepth 20000\nnamespace TuranK4Minus.Shapes."
                + part.capitalize(),
                file=f,
            )
            print("def count : Nat :=", len(shapes), file=f)
            packed_def(f, "mask", shapes, 35)
            packed_def(f, "expanded", list(map(ext, shapes)), 1435, 4)
            packed_def(f, "score", list(map(zig, scores)), 160, 16)
            print("end TuranK4Minus.Shapes." + part.capitalize(), file=f)
        words.append(rows)
        print(part, len(bases), len(shapes), len(canonical), mask, flush=True)
    route_file.write("end TuranK4Minus.RouteData\n")
    route_file.close()
    assert max(total) < 0
    print("largest integer score", max(total), flush=True)
    all_words = np.concatenate(words, axis=1)
    with (args.out / "HostRoutes.lean").open("w") as f:
        print("set_option maxRecDepth 20000\nnamespace TuranK4Minus.HostRoutes", file=f)
        packed_def(
            f,
            "routes",
            [sum(int(v) << (28 * j) for j, v in enumerate(row)) for row in all_words],
            28 * all_words.shape[1],
            1,
        )
        print("end TuranK4Minus.HostRoutes", file=f)


if __name__ == "__main__":
    main()
