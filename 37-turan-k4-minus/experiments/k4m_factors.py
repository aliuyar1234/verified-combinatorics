"""Encode the published integer factors themselves for Lean's ordinary flag evaluator."""

from argparse import ArgumentParser
from bz2 import decompress
from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path
import hashlib
import json

parser = ArgumentParser()
parser.add_argument("certificate", type=Path)
parser.add_argument("output", type=Path)
args = parser.parse_args()
cert = json.loads(args.certificate.read_text())
raw = decompress((args.certificate.parent / cert["published_file"]).read_bytes())
assert hashlib.sha256(raw).hexdigest() == cert["published_sha256"]
d = json.loads(raw)
dim = []
offsets = []
factors = []
keys = {1: {}, 3: {}, 5: {}}
for t, (s, flags, R) in enumerate(
    zip(d["types"], d["flags"], d["r_matrices"], strict=True)
):
    r = int(s[0])
    k = (7 + r) // 2
    ts = sorted(combinations(range(k), 3), key=lambda t: t[::-1])
    offsets.append(len(factors) + 1)
    dim.append(len(R[0]))
    for flag, row in zip(flags, R, strict=True):
        fid = len(factors) + 1
        digits = flag.split(":")[1]
        edges = [
            [int(x) - 1 for x in digits[i : i + 3]] for i in range(0, len(digits), 3)
        ]
        for suffix in permutations(range(r, k)):
            p = tuple(range(r)) + suffix
            mask = sum(1 << ts.index(tuple(sorted(p[i] for i in e))) for e in edges)
            assert keys[r].setdefault(mask, fid) == fid
        data = []
        for x in row:
            v = Fraction(x) * 10**7
            assert v.denominator == 1
            z = v.numerator * 2 if v >= 0 else -v.numerator * 2 - 1
            assert 0 <= z < 2**29
            data.append(z)
        factors.append(sum(v << (29 * i) for i, v in enumerate(data)))


def lookup(f, name, items, default):
    def go(a, b, depth):
        if a + 1 == b:
            key, value = items[a]
            return f"(if i = {key} then {value} else {default})"
        mid = (a + b) // 2
        exp = f"if i < {items[mid][0]} then {go(a, mid, depth + 1)} else {go(mid, b, depth + 1)}"
        if depth % 4:
            return "(" + exp + ")"
        fun = f"{name}_{a}_{b}"
        print(f"private def {fun} (i : Nat) := {exp}", file=f)
        return fun + " i"

    exp = go(0, len(items), 0)
    print(f"def {name} (i : Nat) := {exp}", file=f)


with args.output.open("w") as f:
    print("set_option maxRecDepth 16000\nnamespace TuranK4Minus.Factors", file=f)
    for r, typed in keys.items():
        lookup(f, f"flag{r}", sorted(typed.items()), 0)
    for i, value in enumerate(factors, 1):
        print(f"private def row{i} : Nat := {hex(value)}", file=f)
    lookup(f, "packed", [(i, f"row{i}") for i in range(1, len(factors) + 1)], 0)
    print("def dimensions : Array Nat := #[" + ", ".join(map(str, dim)) + "]", file=f)
    print("def starts : Array Nat := #[" + ", ".join(map(str, offsets)) + "]", file=f)
    print("end TuranK4Minus.Factors", file=f)
