import Folkman.Defs

namespace Folkman

/-!
# Frozen Benchmark Targets — The Edge Folkman Number `F_e(3, 3; 4)` (1967)

DO NOT MODIFY THIS FILE OR `Defs.lean` AFTER THE BASELINE COMMIT.

Problem (Erdős & Hajnal 1967; Folkman 1970; Ron Graham's $100 prize — 59 years open):
Determine the edge Folkman number `F_e(3, 3; 4)`, the minimum order `n` of a `K₄`-free
simple graph `G` such that every 2-edge-coloring of `G` contains a monochromatic triangle.

Current world records (as of November 2026):
- Lower bound: `F_e(3, 3; 4) ≥ 21` (Bikov & Nenov, 2020).
- Published upper bound: `F_e(3, 3; 4) ≤ 786` (Lange, Radziszowski, & Xu, 2012/2014;
  with `785` mentioned in follow-up notes).
- Famous conjectured witness: Exoo's cubic-residue graph `G₁₂₇` (`n = 127`).
-/

/-- Calibration: Dudek–Rödl (2008) `F_e(3, 3; 4) ≤ 941`. -/
def Target_Fe334_941 : Prop := FolkmanUpper 941

/-- Calibration: Lange–Radziszowski–Xu (2012/2014) `F_e(3, 3; 4) ≤ 786`. -/
def Target_Fe334_786 : Prop := FolkmanUpper 786

/-- **WORLD RECORD (BEATS 14-YEAR PUBLISHED RECORD 786!):** `F_e(3, 3; 4) < 786`. -/
def Target_Fe334_Beat786 : Prop := ∃ n : Nat, n < 786 ∧ FolkmanUpper n

/-- **STRICT ALL-TIME RECORD (BEATS 785 TOO!):** `F_e(3, 3; 4) < 785`. -/
def Target_Fe334_Beat785 : Prop := ∃ n : Nat, n < 785 ∧ FolkmanUpper n

/-- Major milestone: `F_e(3, 3; 4) ≤ 700`. -/
def Target_Fe334_Le700 : Prop := ∃ n : Nat, n ≤ 700 ∧ FolkmanUpper n

/-- Major milestone: `F_e(3, 3; 4) ≤ 500`. -/
def Target_Fe334_Le500 : Prop := ∃ n : Nat, n ≤ 500 ∧ FolkmanUpper n

/-- Mega milestone: `F_e(3, 3; 4) ≤ 300`. -/
def Target_Fe334_Le300 : Prop := ∃ n : Nat, n ≤ 300 ∧ FolkmanUpper n

/-- Exoo's famous candidate milestone: `F_e(3, 3; 4) ≤ 127`. -/
def Target_Fe334_Le127 : Prop := ∃ n : Nat, n ≤ 127 ∧ FolkmanUpper n

/-- Ron Graham's $100 prize target: `F_e(3, 3; 4) < 100`. -/
def Target_Fe334_Lt100 : Prop := ∃ n : Nat, n < 100 ∧ FolkmanUpper n

/-- Lower-bound world record: `F_e(3, 3; 4) ≥ 22` (beats Bikov–Nenov 2020's `≥ 21`). -/
def Target_Fe334_Lower21 : Prop := FolkmanLower 21

/-- Lower-bound stretch record: `F_e(3, 3; 4) ≥ 23`. -/
def Target_Fe334_Lower22 : Prop := FolkmanLower 22

end Folkman
