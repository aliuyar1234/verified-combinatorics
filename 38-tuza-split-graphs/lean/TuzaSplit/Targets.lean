import TuzaSplit.Defs

/-!
# Frozen Targets for Tuza's Conjecture (1981) on Split Graphs

DO NOT MODIFY THIS FILE.
Keep this file `sorry`-free; proofs / disproofs belong in separate modules (e.g. `Solution.lean`).
-/

namespace TuzaSplit

/-- **HEADLINE 45-YEAR-OLD OPEN CONJECTURE (Tuza 1981 on ALL Split Graphs):**
Every finite simple split graph satisfies `τ(G) ≤ 2 ν(G)`. -/
def Target_Tuza_Split : Prop :=
  ∀ (n ν : Nat) (G : FinGraph n),
    G.IsSplit → G.TriPackingAtMost ν → G.HasTriCoverAtMost (2 * ν)

/-- **OPEN MILESTONE (Unrestricted Clique Size `≤ k` Split Graphs):**
Every finite simple split graph with clique size at most `k` satisfies `τ(G) ≤ 2 ν(G)`.
At `k = 8`, this already surpasses Botler–Fernandes–Gutiérrez (2021, `K₈`-free)
and Zeng (2026, `|C| = 8` with `≤ 2` active neighborhood types). -/
def Target_Tuza_Split_Clique (k : Nat) : Prop :=
  ∀ (n ν : Nat) (G : FinGraph n),
    G.IsSplitCliqueAtMost k → G.TriPackingAtMost ν → G.HasTriCoverAtMost (2 * ν)

/-- **FULL TUZA'S CONJECTURE (1981 — 45 YEARS OPEN):**
Every finite simple graph satisfies `τ(G) ≤ 2 ν(G)`.
A single split-graph counterexample disproves BOTH `Target_Tuza_Split` and `Target_Tuza_General`! -/
def Target_Tuza_General : Prop :=
  ∀ (n ν : Nat) (G : FinGraph n),
    G.TriPackingAtMost ν → G.HasTriCoverAtMost (2 * ν)

/-- Calibration target: Tuza's conjecture for split graphs with clique size `≤ 7`. -/
abbrev Target_Tuza_Split_K7 : Prop := Target_Tuza_Split_Clique 7

/-- Open target: Tuza's conjecture for ALL split graphs with clique size `≤ 8`. -/
abbrev Target_Tuza_Split_K8 : Prop := Target_Tuza_Split_Clique 8

end TuzaSplit
