import RyserConjecture.Defs

/-!
# Frozen Targets for Ryser's Conjecture (1971)

DO NOT MODIFY THIS FILE.
Keep this file `sorry`-free; proofs / disproofs belong in separate modules (e.g. `Solution.lean`).
-/

namespace RyserConjecture

/-- **Ryser's Conjecture (1971) at `(r, ν)`**:
Every finite `r`-partite `r`-uniform hypergraph with matching number at most `ν`
admits a transversal of size at most `(r - 1) * ν`. -/
def Target_Ryser (r ν : Nat) : Prop :=
  ∀ (m : Nat) (H : PartiteHypergraph r m),
    H.MatchingAtMost ν → H.HasTransversalAtMost ((r - 1) * ν)

/-- **Intersecting Ryser Conjecture (`ν = 1`) at uniformity `r`**:
Every finite pairwise-intersecting `r`-partite `r`-uniform hypergraph has `τ(H) ≤ r - 1`. -/
def Target_Ryser_Intersecting (r : Nat) : Prop :=
  ∀ (m : Nat) (H : PartiteHypergraph r m),
    H.IsIntersecting → H.HasTransversalAtMost (r - 1)

/-- **Gyárfás's Monochromatic Component Cover Conjecture (1977) at `r` colors**:
In every `r`-edge-coloring of any complete graph `K_n`, the vertices can be covered
by at most `r - 1` monochromatic connected components. (Equivalent to `Target_Ryser_Intersecting r`.) -/
def Target_Gyarfas_MonoCover (r : Nat) : Prop :=
  ∀ (n : Nat) (C : EdgeColoring n r),
    C.HasMonoComponentCoverAtMost (r - 1)

/-- **HEADLINE 43-YEAR-OLD OPEN CONJECTURE (`r = 6, ν = 1`):**
Every intersecting 6-partite 6-uniform hypergraph has transversal number `≤ 5`. -/
abbrev Target_Ryser_r6_nu1 : Prop := Target_Ryser_Intersecting 6

/-- **HEADLINE 43-YEAR-OLD OPEN CONJECTURE (Gyárfás form, `r = 6`):**
Every 6-edge-coloring of `K_n` is covered by at most 5 monochromatic connected components. -/
abbrev Target_Gyarfas_r6 : Prop := Target_Gyarfas_MonoCover 6

/-- **OPEN CONJECTURE (`r = 7, ν = 1` — FIRST NON-PRIME-POWER ORDER `q = 6`):**
Every intersecting 7-partite 7-uniform hypergraph has transversal number `≤ 6`.
(Also a prime counterexample target for refuting full Ryser's Conjecture!) -/
abbrev Target_Ryser_r7_nu1 : Prop := Target_Ryser_Intersecting 7

/-- **OPEN CONJECTURE (`r = 4, ν = 3` — DIRECTLY BEATS SEPT 2026 `r = 4, ν = 2`):**
Every 4-partite 4-uniform hypergraph with `ν(H) ≤ 3` has `τ(H) ≤ 9`. -/
abbrev Target_Ryser_r4_nu3 : Prop := Target_Ryser 4 3

/-- **FULL RYSER'S CONJECTURE (1971 — 55 YEARS OPEN):**
For all `r ≥ 1, ν ≥ 0`, every `r`-partite `r`-uniform hypergraph with `ν(H) ≤ ν` has `τ(H) ≤ (r-1)ν`. -/
def Target_Ryser_General : Prop :=
  ∀ r ν : Nat, 1 ≤ r → Target_Ryser r ν

/-- Calibration target: Tuza (1983), `r = 5, ν = 1`. -/
abbrev Target_Ryser_r5_nu1 : Prop := Target_Ryser_Intersecting 5

/-- Calibration target: Gyárfás (1977), `r = 4, ν = 1`. -/
abbrev Target_Ryser_r4_nu1 : Prop := Target_Ryser_Intersecting 4

end RyserConjecture
