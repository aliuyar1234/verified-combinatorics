"""Generate the rooted multipliers, contracted scores and six-root witnesses."""

import argparse
import bz2
import json
from itertools import combinations, permutations
from pathlib import Path

import numpy as np
from k4m_fast_routes import unpack
from k4m_joint_cache import access
from k4m_pack_gram import pack
from k4m_routes import P, ID, inv, triples, bit, zig
from k4m_verify import decode

MOVES = ((1, 1, -2), (1, 2, -3), (1, 1, -1, -1))


def digits(name, values, width, group):
    words = [
        sum(int(v) << (width * j) for j, v in enumerate(values[i : i + group]))
        for i in range(0, len(values), group)
    ]
    assert all(0 <= int(v) < 1 << width for v in values)
    code = access(name + "Word", words, "Nat")
    code.append(
        f"def {name} (i : Nat) := (({name}Word (i/{group})) >>> ({width}*(i%{group}))) &&& {hex(2**width - 1)}"
    )
    return code


def sparse_lookup(name, values):
    items = sorted(values.items())
    lines = []

    def make(a, b, depth):
        if a == b:
            return "0"
        if a + 1 == b:
            key, value = items[a]
            return f"(if n=={key} then {hex(value)} else 0)"
        mid = (a + b) // 2
        body = f"if n<{items[mid][0]} then {make(a, mid, depth + 1)} else {make(mid, b, depth + 1)}"
        if depth % 4:
            return "(" + body + ")"
        label = f"{name}Tree{a}_{b}"
        lines.append(f"private def {label} (n : Nat) := {body}")
        return label + " n"

    root = make(0, len(items), 0)
    lines.append(f"def {name} (n : Nat) := {root}")
    return lines


def project(shape, perms):
    result = np.zeros((len(shape), len(perms)), dtype=np.uint64)
    for shift in range(0, 35, 8):
        small = triples[shift : shift + 8]
        tab = np.zeros((1 << len(small), len(perms)), dtype=np.uint64)
        for j, e in enumerate(small):
            v = np.array(
                [bit[tuple(sorted(P[g][i] for i in e))] for g in perms], dtype=np.uint64
            )
            tab[1 << j : 2 << j] = tab[: 1 << j] | v
        result |= tab[(shape >> shift) & ((1 << len(small)) - 1)]
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for n in ("cert", "images", "routes", "out"):
        parser.add_argument(n, type=Path)
    a = parser.parse_args()
    a.out.mkdir(exist_ok=True, parents=True)
    cert = json.loads(a.cert.read_text())
    p, q, D = cert["p"], cert["q"], cert["factor_denominator"]
    W = cert["weight_denominator"]
    extra, remainder = divmod(W, D)
    assert not remainder and extra > 0 and cert["block_weights"] == [W] * 14
    upper, upper_q = cert.get("degree_ceiling", [28688849, 10**8])
    assert [upper, upper_q] == [28688849, 10**8] and D % upper_q == 0
    pub = json.loads(
        bz2.decompress((a.cert.parent / cert["published_file"]).read_bytes())
    )
    F = json.loads(
        bz2.decompress((a.cert.parent / cert["integer_factors_file"]).read_bytes())
    )
    assert len(F) == 14
    gram = []
    flags = {}
    for t, (kind, encoded, R) in enumerate(
        zip(pub["types"], pub["flags"], F, strict=True)
    ):
        r = int(kind.split(":")[0])
        d = len(R)
        cols = list(map(pack, zip(*R, strict=True)))
        bias = pack([2**143] * d)
        words = [bias + sum(x * y for x, y in zip(row, cols, strict=True)) for row in R]
        gram.append(
            [
                [
                    ((val >> (144 * (d - 1 - j))) % (1 << 144)) - (1 << 143)
                    for j in range(d)
                ]
                for val in words
            ]
        )
        for j, s in enumerate(encoded):
            for tail in permutations(range(r, (7 + r) // 2)):
                v = tuple(range(r)) + tail
                flags[
                    r, sum(bit[tuple(sorted(v[x] for x in e))] for e in decode(s))
                ] = t, j
    weights = {
        k: {}
        for k in ["degrees", "floor", "ceiling"]
        + ["local" + "".join(map(str, d)) for d in MOVES]
    }
    for spec in cert["root_rows"]:
        k = spec["kind"]
        weight, r = divmod(spec["weight"], extra)
        assert r == 0
        colors = (
            [0, 1, 2, 2, 2]
            if k == "degrees"
            else [0, 1, 1, 1, 1]
            if k in ("floor", "ceiling")
            else next(
                list(d) + [0] * (6 - len(d))
                for d in MOVES
                if k == "local" + "".join(map(str, d))
            )
        )
        ed = [
            e
            for j, e in enumerate(t for t in triples if max(t) < len(colors))
            if spec["colex_mask"] >> j & 1
        ]
        for perm in permutations(range(len(colors))):
            if all(colors[v] == colors[perm[v]] for v in range(len(colors))):
                m = sum(bit[tuple(sorted(perm[i] for i in e))] for e in ed)
                assert weights[k].get(m, weight) == weight
                weights[k][m] = weight

    def write(name, lines):
        (a.out / (name + ".lean")).write_text(
            "namespace TuranK4Minus.JointData."
            + name
            + "\n"
            + "\n".join(lines)
            + "\nend TuranK4Minus.JointData."
            + name
            + "\n"
        )

    roots = [f"def p : Nat := {p}", f"def q : Nat := {q}", f"def D : Nat := {D}"]
    roots += digits(
        "signed5", [zig(weights["degrees"].get(i, 0)) for i in range(1024)], 64, 16
    )
    roots += digits("floor5", [weights["floor"].get(i, 0) for i in range(1024)], 64, 16)
    write(
        "Ceiling",
        digits("weight", [weights["ceiling"].get(i, 0) for i in range(1024)], 64, 16),
    )
    curved = [weights["local" + "".join(map(str, d))] for d in MOVES]
    packed = {
        m: sum(tab.get(m, 0) << (64 * j) for j, tab in enumerate(curved))
        for m in set().union(*curved)
    }
    assert all(0 <= v < 2**64 for tab in curved for v in tab.values())
    roots += sparse_lookup("curve6", packed)
    write("Roots", roots)
    images = np.memmap(a.images, mode="r", dtype=np.uint64).reshape(-1, 5040)
    total = [0] * len(images)
    for name, r, count in (
        ("One", 1, 15),
        ("Three", 3, 1106),
        ("Five", 5, 22682),
        ("Degree", 5, 150),
    ):
        k = (7 + r) // 2
        swap = tuple(range(r)) + tuple(range(k, 7)) + tuple(range(r, k))
        perms = [
            j
            for j, row in enumerate(inv)
            if set(row[:r]) == set(range(r))
            and set(row[r:k]) in (set(range(r, k)), set(range(k, 7)))
        ]
        other = [ID[tuple(swap[v] for v in P[j])] for j in perms]
        masks = np.array(
            unpack(a.routes / (name + "Shapes.lean"), "mask", 35, 32, count),
            dtype=np.uint64,
        )
        A = project(masks, perms)
        B = project(masks, other)
        prefix = (1 << len(list(combinations(range(k), 3)))) - 1
        scores = []
        for aa, bb in zip(A, B, strict=True):
            val = 0
            for x, y in zip(map(int, aa), map(int, bb), strict=True):
                if name == "Degree":
                    e0, e1 = bool(x & bit[0, 5, 6]), bool(x & bit[1, 5, 6])
                    val += (
                        2
                        * D
                        * (
                            q * weights["degrees"].get(x & 1023, 0) * (e0 - e1)
                            + weights["floor"].get(x & 1023, 0) * (q * e0 - p)
                        )
                    )
                    val += (
                        2
                        * q
                        * (D // upper_q)
                        * weights["ceiling"].get(x & 1023, 0)
                        * (upper - upper_q * e0)
                    )
                else:
                    left = flags.get((r, x & prefix))
                    right = flags.get((r, y & prefix))
                    if left:
                        t, i = left
                        tt, j = right
                        assert t == tt
                        val += 2 * q * gram[t][i][j]
                    else:
                        assert right is None
                    if name == "Three":
                        val += 2 * (q * (x & 1) - p) * D**2
            scores.append(val)
        write(name, digits("score", list(map(zig, scores)), 192, 10))
        print(name, len(scores), flush=True)
        # Accumulate using the same orientation tokens that Lean proves sound.
        words = unpack(a.routes / "HostRoutes.lean", "routes", 217 * 28, 1, 8157)
        off, num = {
            "One": (0, 70),
            "Three": (70, 105),
            "Five": (175, 21),
            "Degree": (196, 21),
        }[name]
        for host, w in enumerate(words):
            total[host] += sum(
                scores[(w >> (28 * j + 13)) & 32767] for j in range(off, off + num)
            )
    pairs = sorted(combinations(range(6), 2), key=lambda x: x[::-1])
    sixth = [j for j, row in enumerate(inv) if row[6] == 6]
    witnesses = np.zeros((8157, 7), dtype=np.uint32)
    prefix = np.zeros((8157, 7), dtype=np.uint32)
    for last in range(7):
        ix = np.array([j for j, row in enumerate(inv) if row[6] == last])
        ms = np.asarray(images[:, ix]) & ((1 << 20) - 1)
        col = np.argmin(ms, axis=1)
        prefix[:, last] = ms[np.arange(len(ms)), col]
        witnesses[:, last] = ix[col]
    classes = sorted(map(int, np.unique(prefix)))
    assert len(classes) == 106
    index = {m: j for j, m in enumerate(classes)}
    polys = []
    for m, aa in zip(
        classes, project(np.array(classes, dtype=np.uint64), sixth), strict=True
    ):
        poly = [0] * 15
        for h, x in zip(sixth, map(int, aa), strict=True):
            for delta, tab in zip(MOVES, curved, strict=True):
                w = tab.get(x, 0)
                if w:
                    for i, j in combinations(range(len(delta)), 2):
                        key = tuple(sorted((inv[h][i], inv[h][j])))
                        poly[pairs.index(key)] -= 2 * q * D * w * delta[i] * delta[j]
        polys.append(poly)
    six = digits("mask", classes, 20, 16) + digits(
        "coeff", [zig(v) for row in polys for v in row], 192, 8
    )
    write("Six", six)
    routes = []
    for host, (ms, ps) in enumerate(zip(prefix, witnesses, strict=True)):
        w = 0
        for j, (m, pid) in enumerate(zip(map(int, ms), map(int, ps), strict=True)):
            idx = index[m]
            w |= ((idx << 13) | pid) << (20 * j)
            im = int(images[host, pid])
            total[host] += sum(
                c for i, c in enumerate(polys[idx]) if im >> (20 + i) & 1
            )
        routes.append(w)
    write("HostSix", digits("routes", routes, 140, 12))
    print("maximum integer score", max(total), flush=True)
    assert max(total) < 0
    sixrefs = []
    for j in sixth:
        sixrefs.append("([" + ",".join(map(str, inv[j])) + f"],{j})")
    codes = []
    subset = []
    for j, aa in enumerate(project(np.array(classes, dtype=np.uint64), sixth)):
        ix = [
            i
            for i, x in enumerate(map(int, aa))
            if any(tab.get(x, 0) for tab in curved)
        ]
        if ix:
            name = f"active{j}"
            codes.append(
                f"private def {name} : List (List (Fin 7) × Nat) := ["
                + ", ".join(sixrefs[i] for i in ix)
                + "]"
            )
            subset.append(name)
        else:
            subset.append("[]")
    codes.append(
        "private def table : Array (List (List (Fin 7) × Nat)) := #["
        + ", ".join(subset)
        + "]"
    )
    codes.append("def active (j : Nat) := table[j]?.getD []")
    write("ActiveSix", codes)
    write(
        "Orders",
        ["def refs : List (List (Fin 7) × Nat) := [" + ",\n".join(sixrefs) + "]"],
    )


if __name__ == "__main__":
    main()
