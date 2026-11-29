"""Emit finite basis and expansion checks linking the packed orbit operations to edges."""

from pathlib import Path
from itertools import combinations

root = Path(__file__).resolve().parents[1] / "lean/TuranK4Minus"
triples = sorted(combinations(range(7), 3), key=lambda t: t[::-1])
sets = [sum(1 << i for i in t) for t in triples]


def packed(values, width):
    return hex(sum(x << (width * i) for i, x in enumerate(values)))


s = """import TuranK4Minus.OrbitCheck
import TuranK4Minus.PackedPermutation
import TuranK4Minus.ScoreCheck

namespace TuranK4Minus.Orbit
open PackedPermutation (middle radix place apply_kernel)
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096

def atVertex (p v : Nat) := (vertexMaps p >>> (3*v)) &&& 7
"""
for j, name in enumerate(("a", "b", "c")):
    s += f"def {name} (i : Nat) := ({packed([t[j] for t in triples], 3)} >>> (3*i)) &&& 7\n"
s += f"def indexOf (bits : Nat) := ({packed([sets.index(i) if i in sets else 35 for i in range(128)], 6)} >>> (6*bits)) &&& 63\n"
s += """def targetEdge (p i : Nat) := indexOf ((1 <<< atVertex p (a i)) |||
  (1 <<< atVertex p (b i)) ||| (1 <<< atVertex p (c i)))

def unit (i : Nat) := 1 <<< (41*i)

def checkBasis (p : Nat) := (List.range 35).all fun i =>
  let v := kernels p * unit i
  let t := targetEdge p i
  decide (t < 35) && (middle v == (1 <<< t)) && decide (v % place ≤ (place-1)/35)

def edgeIndices (h : Nat) := (List.range 35).filter (fun i => h.testBit i)
def checkHost (i : Nat) := (expanded i == ((edgeIndices (host i)).map unit).sum) &&
  (host i == ScoreTable.field i 0)

def checkVertices (p : Nat) :=
  decide (((List.range 7).map (atVertex p)).Perm (List.range 7)) &&
  decide (((List.range 35).map (targetEdge p)).Perm (List.range 35))
"""


def emit(fn, limit, gsize):
    global s
    cf = fn + "Batch"
    s += f"\ndef {cf} (k : Nat) := (List.range (min {gsize} ({limit}-{gsize}*k))).all (fun j => {fn} ({gsize}*k+j))\n"
    nb = (limit + gsize - 1) // gsize
    for k in range(nb):
        s += f"private theorem {fn}{k} : {cf} {k} = true := by decide +kernel\n"
    s += f"""
private theorem {cf}Ok (k : Nat) (h : {cf} k = true) (i : Nat)
    (lo : {gsize}*k ≤ i) (hi : i < {gsize}*k+{gsize}) (bound : i < {limit}) : {fn} i = true := by
  have hj : i-{gsize}*k ∈ List.range (min {gsize} ({limit}-{gsize}*k)) := List.mem_range.mpr (by omega)
  simpa [Nat.add_sub_of_le lo] using List.all_eq_true.mp h _ hj

theorem {fn}_ok (i : Nat) (hi : i < {limit}) : {fn} i = true := by
"""

    def tree(a, b, ind):
        if a + 1 == b:
            return ind + f"exact {cf}Ok {a} {fn}{a} i (by omega) (by omega) hi\n"
        m = (a + b) // 2
        return (
            ind
            + f"by_cases h{m} : i < {m * gsize}\n"
            + ind
            + "· "
            + tree(a, m, ind + "  ").lstrip()
            + ind
            + "· "
            + tree(m, b, ind + "  ").lstrip()
        )

    s += tree(0, nb, "  ")


emit("checkBasis", 5040, 64)
emit("checkHost", 8157, 64)
emit("checkVertices", 5040, 128)
s += """

def image (p h : Nat) := ((edgeIndices h).map (fun i => 1 <<< targetEdge p i)).sum

theorem kernel_image {p i : Nat} (hp : p < 5040) (hi : i < 8157) :
    middle (expanded i * kernels p) = image p (host i) := by
  have hx := checkHost_ok i hi
  simp only [checkHost,Bool.and_eq_true,beq_iff_eq] at hx
  rw [hx.1,Nat.mul_comm]
  unfold image
  have coeff (j) (hj : j ∈ edgeIndices (host i)) := List.all_eq_true.mp (checkBasis_ok p hp) j (List.mem_filter.mp hj).1
  apply apply_kernel
  · exact Nat.le_trans (List.length_filter_le ..) (by simp)
  · intro j hj
    have h := coeff j hj
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    exact h.1.2
  · intro j hj
    have h := coeff j hj
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    exact h.2
  · intro j hj
    have h := coeff j hj
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    have hj' : targetEdge p j < 35 := h.1.1
    have hn : 1 <<< targetEdge p j ≤ 2^35 := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.le_trans hn (by decide)

end TuranK4Minus.Orbit
"""
(root / "OrbitBasis.lean").write_text(s)
