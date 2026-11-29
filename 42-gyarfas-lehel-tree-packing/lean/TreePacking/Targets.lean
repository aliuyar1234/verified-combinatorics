import TreePacking.Defs

namespace TreePacking

/-- The Gyárfás–Lehel Tree Packing Conjecture at fixed order `n`:
    any sequence of trees `T₁, T₂, ..., Tₙ` (where `Tₖ` has `k` vertices)
    packs edge-disjointly into `Kₙ`. -/
def Target_TPC_Order (n : Nat) : Prop :=
  ∀ T : (i : Fin n) → FinGraph (i.val + 1),
    (∀ i : Fin n, (T i).IsTree) → PacksIntoKn T

/-- **HEADLINE 50-YEAR-OLD OPEN CONJECTURE (Gyárfás–Lehel 1976 / Erdős Problem #743):**
    The Tree Packing Conjecture holds for every finite order `n`. -/
def Target_TPC_All : Prop :=
  ∀ n : Nat, Target_TPC_Order n

/-- Calibration milestone: Fishburn (1983) `n = 9`. -/
abbrev Target_TPC_9 : Prop := Target_TPC_Order 9

/-- Calibration milestone: `n = 10`. -/
abbrev Target_TPC_10 : Prop := Target_TPC_Order 10

/-- Calibration milestone: `n = 11` (current exact computational frontier). -/
abbrev Target_TPC_11 : Prop := Target_TPC_Order 11

/-- **NEW ALL-TIME EXACT-ORDER WORLD RECORD:** `n = 12` (past `n = 11`!). -/
abbrev Target_TPC_12 : Prop := Target_TPC_Order 12

/-- **STRETCH EXACT-ORDER WORLD RECORD:** `n = 13`. -/
abbrev Target_TPC_13 : Prop := Target_TPC_Order 13

/-- **MEGA-STRETCH EXACT-ORDER WORLD RECORD:** `n = 14`. -/
abbrev Target_TPC_14 : Prop := Target_TPC_Order 14

/-- **OPEN INFINITE FAMILY (ALL `n`):** Tree Packing Conjecture for all caterpillars. -/
def Target_TPC_Caterpillars : Prop :=
  ∀ (n : Nat) (T : (i : Fin n) → FinGraph (i.val + 1)),
    (∀ i : Fin n, (T i).IsTree ∧ (T i).IsCaterpillar) → PacksIntoKn T

/-- **OPEN INFINITE FAMILY (ALL `n`):** Tree Packing Conjecture for all trees of diameter `≤ 4`. -/
def Target_TPC_Diam4 : Prop :=
  ∀ (n : Nat) (T : (i : Fin n) → FinGraph (i.val + 1)),
    (∀ i : Fin n, (T i).IsTree ∧ (T i).DiamAtMost 4) → PacksIntoKn T

/-- **OPEN INFINITE FAMILY (ALL `n`):** Tree Packing Conjecture for all trees of maximum degree `≤ 3`. -/
def Target_TPC_MaxDeg3 : Prop :=
  ∀ (n : Nat) (T : (i : Fin n) → FinGraph (i.val + 1)),
    (∀ i : Fin n, (T i).IsTree ∧ (T i).MaxDegAtMost 3) → PacksIntoKn T

/-- **OPEN INFINITE FAMILY (ALL `n`):** Tree Packing Conjecture for all trees with at most `L` leaves. -/
def Target_TPC_MaxLeaves (L : Nat) : Prop :=
  ∀ (n : Nat) (T : (i : Fin n) → FinGraph (i.val + 1)),
    (∀ i : Fin n, (T i).IsTree ∧ (T i).leafCount ≤ L) → PacksIntoKn T

end TreePacking
