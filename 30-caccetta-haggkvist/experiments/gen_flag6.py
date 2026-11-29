"""Generate kernel-checkable Gram blocks and five-root multipliers for a six-position certificate."""

import itertools
import json
import sys
from pathlib import Path

from ch_check import digits, encode, flag, pairs
from ch6_hosts import hosts
from gen_canon6 import packed

sys.set_int_max_str_digits(0)
ROOT = Path(__file__).resolve().parents[1] / "lean/CaccettaHaggkvist"
CERT = json.loads(Path(sys.argv[1]).read_text())
RANK = {
    r: max(len(b["factors"]) for b in CERT["squares"] if b["roots"] == r)
    for r in [0, 2, 4]
}
ranks = {}
indices = {}
imports = []


def emit(name, imports, body):
    file = ROOT / (name + ".lean")
    content = (
        "".join("import CaccettaHaggkvist." + i + "\n" for i in imports)
        + "\nnamespace CaccettaHaggkvist.Flag6Data\nopen Canon6\n"
        + "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
        + "set_option linter.unusedVariables false\n"
        + body
        + "\nend CaccettaHaggkvist.Flag6Data\n"
    )
    if not file.exists() or file.read_text() != content:
        file.write_text(content)


def tree(name, vals, typ="Nat", private=True):
    def branch(a, b):
        if b - a == 1:
            return str(vals[a])
        m = (a + b) // 2
        return f"(if j < {m} then {branch(a, m)} else {branch(m, b)})"

    if not vals:
        raise ValueError("empty tree")
    return (
        f"{'private ' if private else ''}def {name} (j : Nat) : {typ} :=\n  "
        + branch(0, len(vals))
        + "\n"
    )


def zz(v):
    return 2 * v if v >= 0 else -2 * v - 1


def bunch(col, width):
    return sum(zz(x) << (width * k) for k, x in enumerate(col))


for b in CERT["squares"]:
    r, t = b["roots"], b["type"]
    name = f"B{r}_{t}"
    module = "Flag6" + name
    rows = [dict(v) for d, v in b["factors"] if d == 1]
    assert len(rows) == len(b["factors"])
    flags = sorted({f for row in rows for f in row})
    dim = len(flags)
    rank = RANK[r]
    indices[r, t] = {f: i for i, f in enumerate(flags)}
    ranks[r, t] = name
    cols = [[row.get(f, 0) for row in rows] for f in flags]
    maxval = max(abs(x) for col in cols for x in col)
    radius = maxval
    B = 1 << (2 * rank * radius**2).bit_length()
    width = (2 * maxval + 1).bit_length()
    dw = (2 * rank * radius**2 + 1).bit_length()
    dots = [[sum(x * y for x, y in zip(u, v, strict=True)) for v in cols] for u in cols]
    rowpacks = []
    for row in rows:
        v = 0
        for f in flags:
            v = B * v + row.get(f, 0)
        rowpacks.append(v)
    rowpacks += [0] * (rank - len(rows))
    body = tree("coeffPack", [bunch(col, width) for col in cols]) + tree(
        "dotPack", [bunch(v, dw) for v in dots]
    )
    body += tree("rowPack", rowpacks, "Int")
    body += f"""def {name} : LocalGram {rank} where
  size := {dim}
  coef i k := getSigned (coeffPack i) {width} k
  cached i j := getSigned (dotPack i) {dw} j
  row := rowPack
  radius := {radius}
  base := {B}

theorem {name}_ok : {name}.check = true := by decide +kernel
"""
    emit(module, ["PackedGram6"], body)
    imports.append(module)

body = ""
for r in [0, 2, 4]:
    n = (6 + r) // 2
    count = 3 ** len(pairs(n))
    ids = [127] * count
    for code in range(count):
        a = digits(code, n)
        t = encode(a, tuple(range(r)))
        f = flag(code, n, r)
        ids[code] = indices.get((r, t), {}).get(f, 127)
    body += packed(f"index{r}", ids, 7)
    if r == 0:
        body += f"def gram0 := mkGram {RANK[r]} (fun _ => B0_0) (fun _ => B0_0_ok)\n"
        continue
    # Unknown root types use a zero-dimensional block.
    rank = RANK[r]
    body += f"private def empty{r} : LocalGram {rank} := ⟨0, fun _ _ => 0, fun _ _ => 0, fun _ => 0, 0, 1⟩\n"
    body += f"private theorem empty{r}_ok : empty{r}.check = true := by decide\n"
    named = sorted((t, x) for (k, t), x in ranks.items() if k == r)

    # A balanced choice tree for values and their proofs.
    def choose(items):
        if not items:
            return f"⟨empty{r}, empty{r}_ok⟩"
        i = len(items) // 2
        t, x = items[i]
        return f"if n = {t} then ⟨{x}, {x}_ok⟩ else if n < {t} then {choose(items[:i])} else {choose(items[i + 1 :])}"

    body += f"private def pick{r} (n : Nat) : {{g : LocalGram {rank} // g.check = true}} :=\n  {choose(named)}\n"
    body += f"def gram{r} := mkGram {rank} (fun n => (pick{r} n).val) (fun n => (pick{r} n).property)\n"
    body += f"""def dimension{r} (t : Nat) := (pick{r} t).val.size
theorem inactive{r} {{t : Nat}} (h : dimension{r} t = 0) (i j : Nat) :
    gram{r}.dot t i j = 0 := by
  change (pick{r} t).val.size = 0 at h
  simp [gram{r}, mkGram, h]
"""
for n in [2, 3, 4, 5]:
    expr = "0"
    for i, j in reversed(pairs(n)):
        expr = f"trit (cell g {i} {j}) + 3*({expr})"
    body += f"def key{n} (g : Matrix) : Nat := {expr}\n"
body += """def gramFeatures : GramFeatures where
  zero := gram0
  two := gram2
  four := gram4
  flag0 g := index0 (key3 g)
  type2 := key2
  flag2 g := index2 (key4 g)
  type4 := key4
  flag4 g := index4 (key5 g)
"""
emit("Flag6Grams", imports, body)


def liststr(xs):
    return "[" + ",".join(map(str, xs)) + "]"


linear = {(k, t, m): v for k, t, m, v in CERT["linear"]}
keys = sorted(hosts(5))
ids = [0] * 59049
degs = ["[]"]
wits = ["[]"]
for i, t in enumerate(keys):
    ids[t] = i + 1
    a = digits(t, 5)
    aut = [v for v in itertools.permutations(range(5)) if encode(a, v) == t]
    dr = []
    wr = []
    for m in range(1, 32):
        par = [i for i in range(5) if m & 1 << i]
        stab = sum({v[i] for i in par} == set(par) for v in aut)
        mul = 120 // stab
        if (0, t, m) in linear:
            assert len(par) == 1
            dr.append(f"({par[0]}, {mul * linear[0, t, m]})")
        if (1, t, m) in linear:
            w = next(j for j in range(5) if all(j == i or a[i][j] == 1 for i in par))
            wr.append(f"⟨{liststr(par)}, {w}, {mul * linear[1, t, m]}⟩")
    degs.append(liststr(dr))
    wits.append(liststr(wr))
body = (
    packed("fiveIndex", ids, 9)
    + tree("degrees", degs, "List (Fin 5 × Int)")
    + tree("witnesses", wits, "List WRow")
)
body += """attribute [local irreducible] fiveIndex key5 degrees witnesses
def linearFeatures : LinearFeatures where
  degree g := if fiveIndex (key5 g) = 0 then [] else degrees (fiveIndex (key5 g))
  witnessed g := if fiveIndex (key5 g) = 0 then [] else witnesses (fiveIndex (key5 g))
theorem zero_rows (g : Matrix) (h : fiveIndex (key5 g) = 0) :
    linearFeatures.degree g = [] ∧ linearFeatures.witnessed g = [] := by
  exact ⟨if_pos h, if_pos h⟩
"""
body += f"def thresholdP := {CERT['p']}\ndef thresholdQ := {CERT['q']}\n"
body += "def score := rawScore gramFeatures linearFeatures thresholdP thresholdQ\n"
emit("Flag6Data", ["Flag6Grams"], body)
