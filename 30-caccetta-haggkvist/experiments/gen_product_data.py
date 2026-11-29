"""Write Lean weighted Gram data and group scores for an integer certificate."""

import json
import sys
from collections import defaultdict
from itertools import combinations
from pathlib import Path

from gen_canon6 import packed
from ch_check import digits, flag

root = Path(__file__).resolve().parents[1] / "lean/CaccettaHaggkvist"


def emit(name, imports, body):
    text = (
        "".join(f"import CaccettaHaggkvist.{i}\n" for i in imports)
        + "\nnamespace CaccettaHaggkvist.Canon6\nopen Density FlagCertificate\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
        + body
        + "\nend CaccettaHaggkvist.Canon6\n"
    )
    path = root / (name + ".lean")
    if not path.exists() or path.read_text() != text:
        path.write_text(text)


def zig(v):
    return 2 * v if v >= 0 else -2 * v - 1


def store(name, values):
    return packed(name, values, max(1, max(values).bit_length()), group=16)


def mkey(n, g="g"):
    return (
        "pack ["
        + ",".join(f"cell {g} {i} {j}" for i, j in combinations(range(n), 2))
        + "]"
    )


def block_id(b):
    return (
        "P"
        + str(b["roots"])
        + "_"
        + str(b["type"])
        + "_"
        + str(b["extension"])
        + "_"
        + "_".join(map(str, b["parents"]))
    )


def build(cert):
    K = max([1] + [len(b["parents"]) for b in cert["products"]])
    groups = defaultdict(list)
    for b in cert["products"]:
        groups[b["roots"], b["type"]].append(b)
    emit(
        "ProductGram6",
        ["PackedGram6", "ProductTail6"],
        """def unzig (z : Nat) : Int := if z%2=0 then (z/2 : Nat) else -((z/2+1 : Nat) : Int)
def scalarGram : Gram where
  rank := 1
  coeff _ _ _ := 1
  dot _ _ _ := 1
  correct := by intros; rfl

def finiteGram (dim rank : Nat) (coef table : Nat → Nat → Int)
    (h : everyNat dim (fun i => everyNat dim (fun j => decide (table i j =
      s (List.range rank) (fun k => coef i k * coef j k)))) = true) : Gram where
  rank := rank
  coeff _ i k := if i < dim then coef i k else 0
  dot _ i j := if i < dim ∧ j < dim then table i j else 0
  correct := by
    intro t i j
    by_cases hi : i < dim <;> by_cases hj : j < dim
    · simpa [hi,hj] using of_decide_eq_true (everyNat_spec (everyNat_spec h i hi) j hj)
    all_goals simp [hi,hj,s_const]
""",
    )
    imports = []
    for (r, t), blocks in sorted(groups.items()):
        prefix = f"prod{r}T{t}"
        content = ""
        tails = defaultdict(list)
        lastrow = {}
        for b in blocks:
            name = block_id(b)
            s = b["extension"]
            par = b["parents"]
            k = len(par)
            weight = cert["q"] ** (K - k)
            if s == 0:
                row = b["factors"]
                if len(row) != 1:
                    raise ValueError("expected a scalar product")
                d, fs = row[0]
                if fs != [[0, 1]]:
                    raise ValueError("unexpected scalar square")
                weight *= d
                gram = "scalarGram"
                idx = "fun _ => 0"
            else:
                rows = [dict(f) for d, f in b["factors"] if d == 1]
                if len(rows) != len(b["factors"]):
                    raise ValueError("expected unit-weight Gram factors")
                labels = sorted({a for f in rows for a in f})
                dim = len(labels)
                rank = len(rows)
                codeindex = {a: i for i, a in enumerate(labels)}
                indices = [
                    codeindex.get(flag(a, r + s, r), dim)
                    for a in range(3 ** ((r + s) * (r + s - 1) // 2))
                ]
                content += store(name + "Index", indices)
                content += store(
                    name + "Coef", [zig(f.get(a, 0)) for a in labels for f in rows]
                )
                content += store(
                    name + "Dot",
                    [
                        zig(sum(f.get(a, 0) * f.get(b, 0) for f in rows))
                        for a in labels
                        for b in labels
                    ],
                )
                content += f"def {name}Gram := finiteGram {dim} {rank} (fun i k => unzig ({name}Coef (i*{rank}+k))) (fun i j => unzig ({name}Dot (i*{dim}+j))) (by decide +kernel)\n"
                gram = name + "Gram"
                idx = f"fun g => {name}Index ({mkey(r + s)})"
            ps = []
            g = digits(t, r)
            for mask in par:
                inds = [i for i in range(r) if mask >> i & 1]
                w = next(
                    w for w in range(r) if all(w == i or g[i][w] == 1 for i in inds)
                )
                ps.append("⟨[" + ",".join(map(str, inds)) + f"],{w}⟩")
            content += f"def {name} : ProductBlock {r} := ⟨{s},[{','.join(ps[:-1])}],fun _ => true,({idx}),{gram},{weight}⟩\n"
            tails[par[-1]].append(name)
            lastrow[par[-1]] = ps[-1]
        records = [f"⟨{lastrow[m]},[{','.join(tails[m])}]⟩" for m in sorted(tails)]
        content += (
            f"def {prefix}Groups : List (TailGroup {r}) := [{','.join(records)}]\n"
        )
        content += f"def {prefix} := tailBlocks {prefix}Groups\n"
        nm = f"ProductData6_{r}_{t}"
        emit(nm, ["ProductGram6"], content)
        imports.append(nm)
    content = ""
    for r in range(1, 5):
        chain = "[]"
        for rr, t in reversed(sorted(groups)):
            if rr == r:
                chain = f"(if t={t} then prod{r}T{t} else {chain})"
        content += f"def prodList{r} (t : Nat) : List (ProductBlock {r}) := {chain}\n"
        content += f"def prodFamily{r} (g : Matrix) := prodList{r} ({mkey(r)})\n"
    content += f"def prodP : Nat := {cert['p']}\ndef prodQ : Nat := {cert['q']}\ndef prodPower : Nat := {cert['q'] ** (K - 1)}\n"
    content += (
        "def productScore (g : Matrix) : Int := "
        + " + ".join(f"groupScore prodFamily{r} prodP prodQ g" for r in range(1, 5))
        + "\n"
    )
    content += """theorem productScore_nonneg {n} (G : OrientedGraph n) (hw : WitnessHyp G prodP prodQ) :
    0 ≤ sampleTotal (List.finRange n) (fun xs => productScore (sampled G xs)) := by
  unfold sampleTotal productScore
  simp only [total6_add]
  exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg
    (group_nonneg (by decide) prodFamily1 G hw) (group_nonneg (by decide) prodFamily2 G hw))
    (group_nonneg (by decide) prodFamily3 G hw)) (group_nonneg (by decide) prodFamily4 G hw)
"""
    emit("ProductData6", imports, content)


if __name__ == "__main__":
    build(json.loads(Path(sys.argv[1]).read_text()))
