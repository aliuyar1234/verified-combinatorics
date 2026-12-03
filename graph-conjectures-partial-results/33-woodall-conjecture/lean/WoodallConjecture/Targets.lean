import WoodallConjecture.Defs

/-!
# Frozen Targets for Woodall's Conjecture (1978)

DO NOT MODIFY THIS FILE.
Keep this file `sorry`-free; proofs / disproofs belong in separate modules (e.g. `Solution.lean`).
-/

namespace WoodallConjecture

/-- **Woodall's Conjecture (1978) at parameter `k`** (directed multigraphs):
Every finite directed multigraph whose minimum dicut has size at least `k`
admits `k` pairwise arc-disjoint dijoins. -/
def Target_Woodall (k : Nat) : Prop :=
  ∀ (n m : Nat) (D : FinMultiDigraph n m),
    D.MinDicutAtLeast k → D.HasDisjointDijoins k

/-- **Simple-digraph form of Woodall's Conjecture at parameter `k`**:
Every finite simple digraph whose minimum dicut has size at least `k`
admits `k` pairwise arc-disjoint dijoins. (Equivalent to `Target_Woodall k` via
replacing vertices by bidirectional cliques.) -/
def Target_Woodall_Simple (k : Nat) : Prop :=
  ∀ (n : Nat) (D : FinSimpleDigraph n),
    D.MinDicutAtLeast k → D.HasDisjointDijoins k

/-- **HEADLINE 50-YEAR-OLD OPEN CONJECTURE (`k = 3`):**
Every finite directed multigraph with minimum dicut at least 3 packs 3 disjoint dijoins. -/
abbrev Target_Woodall_k3 : Prop := Target_Woodall 3

/-- **HEADLINE 50-YEAR-OLD OPEN CONJECTURE (simple digraphs, `k = 3`):** -/
abbrev Target_Woodall_Simple_k3 : Prop := Target_Woodall_Simple 3

/-- **FULL WOODALL'S CONJECTURE (1978 — 50 YEARS OPEN):**
For every `k`, minimum dicut `≥ k` implies `k` pairwise disjoint dijoins. -/
def Target_Woodall_General : Prop :=
  ∀ k : Nat, Target_Woodall k

/-- **FULL WOODALL'S CONJECTURE (simple digraphs):** -/
def Target_Woodall_Simple_General : Prop :=
  ∀ k : Nat, Target_Woodall_Simple k

/-- **OPEN WEAKER CONJECTURE (`(K, 3)` packing):**
Does there exist ANY constant `K` such that minimum dicut `≥ K` guarantees 3 disjoint dijoins?
(Still wide open for 50 years!) -/
def Target_Woodall_Exists_K_For_3 : Prop :=
  ∃ K : Nat, ∀ (n m : Nat) (D : FinMultiDigraph n m),
    D.MinDicutAtLeast K → D.HasDisjointDijoins 3

/-- Calibration target: `k = 2` (folklore / Seymour–DeVos). -/
abbrev Target_Woodall_k2 : Prop := Target_Woodall 2

end WoodallConjecture
