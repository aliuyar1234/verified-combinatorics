import RyserNonIntersecting.Defs

/-!
# Frozen Targets for Non-Intersecting Ryser's Conjecture (1971)

DO NOT MODIFY THIS FILE.
Keep this file `sorry`-free; proofs / disproofs belong in separate modules (e.g. `Solution.lean`).
-/

namespace RyserNonIntersecting

/-- **Ryser's Conjecture (1971) at `(r, ν)`**:
Every finite `r`-partite `r`-uniform hypergraph with matching number at most `ν`
admits a transversal of size at most `(r - 1) * ν`. -/
def Target_Ryser (r ν : Nat) : Prop :=
  ∀ (m : Nat) (H : PartiteHypergraph r m),
    H.MatchingAtMost ν → H.HasTransversalAtMost ((r - 1) * ν)

/-- **HEADLINE 55-YEAR-OLD OPEN CONJECTURE (`r = 5, ν = 2`):**
Every finite 5-partite 5-uniform hypergraph with `ν(H) ≤ 2` has `τ(H) ≤ 8`.
(Only ONE vertex below the trivial `5 + 4 = 9` bound from Tuza's `r = 5, ν = 1`!) -/
abbrev Target_Ryser_r5_nu2 : Prop := Target_Ryser 5 2

/-- **HEADLINE 55-YEAR-OLD OPEN CONJECTURE (`r = 4, ν = 3`):**
Every finite 4-partite 4-uniform hypergraph with `ν(H) ≤ 3` has `τ(H) ≤ 9`.
(Directly beats Patrick White's Sept 2026 `r = 4, ν = 2` theorem; only ONE vertex below `4 + 6 = 10`!) -/
abbrev Target_Ryser_r4_nu3 : Prop := Target_Ryser 4 3

/-- **CALIBRATION & INDUCTIVE WEAPON (`r = 4, ν = 2`, Patrick White Sept 2026 / Tuza 1979):**
Every finite 4-partite 4-uniform hypergraph with `ν(H) ≤ 2` has `τ(H) ≤ 6`. -/
abbrev Target_Ryser_r4_nu2 : Prop := Target_Ryser 4 2

/-- Calibration target: Tuza (1983), `r = 5, ν = 1` (`τ(H) ≤ 4`). -/
abbrev Target_Ryser_r5_nu1 : Prop := Target_Ryser 5 1

end RyserNonIntersecting
