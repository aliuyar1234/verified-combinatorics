import ReedTriangleFree.Defs

/-!
# Frozen Targets for Reed's Conjecture on Small-Δ Triangle-Free Graphs (1998)

DO NOT MODIFY THIS FILE.
Keep this file `sorry`-free; proofs / disproofs belong in separate modules (e.g. `Solution.lean`).
-/

namespace ReedTriangleFree

/-- Every finite triangle-free graph with maximum degree at most `Δ` is `k`-colorable. -/
def Target_Reed_TriangleFree (Δ k : Nat) : Prop :=
  ∀ (n : Nat) (G : FinGraph n),
    G.TriangleFree → G.MaxDegAtMost Δ → G.Colorable k

/-- **HEADLINE 28-YEAR-OLD OPEN CONJECTURE (Reed 1998, `Δ = 6, ω = 2`):**
Every finite triangle-free graph with maximum degree `≤ 6` is `5`-colorable. -/
abbrev Target_Reed_Delta6_TriangleFree : Prop := Target_Reed_TriangleFree 6 5

/-- **STRONGER HEADLINE 28-YEAR-OLD OPEN CONJECTURE (Reed 1998, `Δ = 5, ω = 2`):**
Every finite triangle-free graph with maximum degree `≤ 5` is `4`-colorable.
Implies `Target_Reed_Delta6_TriangleFree` via maximal independent set deletion;
a counterexample disproves Reed's Conjecture outright! -/
abbrev Target_Reed_Delta5_TriangleFree : Prop := Target_Reed_TriangleFree 5 4

/-- **STRETCH OPEN CONJECTURE (Reed 1998, `Δ = 7, ω = 2`):**
Every finite triangle-free graph with maximum degree `≤ 7` is `5`-colorable. -/
abbrev Target_Reed_Delta7_TriangleFree : Prop := Target_Reed_TriangleFree 7 5

/-- Calibration target: Brooks' theorem for triangle-free graphs with `Δ ≤ 3`. -/
abbrev Target_Brooks_TriangleFree_Delta3 : Prop := Target_Reed_TriangleFree 3 3

/-- Calibration target: Brooks' theorem for triangle-free graphs with `Δ ≤ 4`. -/
abbrev Target_Brooks_TriangleFree_Delta4 : Prop := Target_Reed_TriangleFree 4 4

end ReedTriangleFree
