"""Lift a function of two packed keys to its exact average on six sampled vertices."""

from pathlib import Path
from gen_product_data import emit

root = Path(__file__).resolve().parents[1] / "lean/CaccettaHaggkvist"
base = (root / "BatchScore6.lean").read_text()
s = base[base.index("private theorem self_rel") : base.index("def fromKeys")]
s += """def twoKeyLane (f : Nat → Nat → Int) (u : Nat) := f ((u >>> 32)%65536) ((u >>> 64)%256)
private theorem two_key_extract (f : Nat → Nat → Int) (m : Grid) (h : ∀ i j, m i j < 3) :
    twoKeyLane f (laneKey m) = f (left5Key m) (lastKey m) := by
  have a := left3Bound m h
  have b := right3Bound m h
  have c := root2Bound m h
  have d := left4Bound m h
  have e := right4Bound m h
  have f₀ := left5Bound m h
  have g := right5Bound m h
  have v := lastBound m h
  unfold twoKeyLane laneKey
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
  congr 1 <;> omega

variable (f : Nat → Nat → Int) (raw : Matrix → Int)
variable (hkeys : ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : E,
  let g := make6 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
  f (left5Key (slot g)) (lastKey (slot g)) = raw g)
"""
s += base[
    base.index("private theorem slotBound") : base.index("private theorem congrTwo")
]
s += """private theorem two_key_matrix (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : E) :
    let g := make6 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
    twoKeyLane f (laneKey (slot g)) = raw g := by
  dsimp only
  rw [two_key_extract _ _ (slotBound _)]
  exact hkeys ..
"""
part = (
    base[base.index("theorem eval_sample") : base.index("def fastScore")]
    .replace("theorem eval_sample", "private theorem two_key_sample")
    .replace("laneEval", "twoKeyLane f")
    .replace("Flag6Data.score", "raw")
    .replace("eval_matrix ..", "two_key_matrix f raw hkeys ..")
)
s += "include hkeys in\n" + part
part = (
    base[base.index("theorem fast_sample") : base.index("end CaccettaHaggkvist.Canon6")]
    .replace("theorem fast_sample", "theorem two_key_average")
    .replace(
        "fastScore (sampled G xs)",
        "laneSum laneBase (twoKeyLane f) 720 (fastKeys (slot (sampled G xs)))",
    )
    .replace("  unfold fastScore\n", "")
    .replace("Flag6Data.score", "raw")
    .replace("eval_sample]", "two_key_sample f raw hkeys]")
)
s += "include hkeys in\n" + part
s = s.replace(
    "private theorem two_key_matrix", "include hkeys in\nprivate theorem two_key_matrix"
)
emit("ProductLaneProof6", ["BatchScore6"], s)
s = """theorem product_gate_sample {n} (G : OrientedGraph n) (xs : List (Fin n)) (len : xs.length=6) :
    productGate (sampled G xs) = symmetricScore productScore (sampled G xs) :=
  two_key_average fastProductKeys productScore productKeys_matrix G xs len

def recordScore (g : Matrix) := (gatePower : Int)*Flag6Data.score g + 120*productScore g

theorem record_gate_sample {n} (G : OrientedGraph n) (xs : List (Fin n)) (len : xs.length=6) :
    recordGate (sampled G xs) = symmetricScore recordScore (sampled G xs) := by
  rw [recordGate_split,gatedScore_eq,class_score_sample G xs len,product_gate_sample G xs len]
  simp only [symmetricScore,recordScore,s_add,s_mul]
"""
emit(
    "ProductKernel6",
    [
        "RecordGate6",
        "GateScore6",
        "ProductKeysProof6",
        "ClassScore6",
        "ProductLaneProof6",
    ],
    s,
)
