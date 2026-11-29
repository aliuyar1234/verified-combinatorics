import MMSConjecture.Defs

/-!
Exact formal target statements for the Manickam–Miklós–Singhi (MMS) Conjecture (1988).
Keep this file `sorry`-free; proofs / disproofs belong in separate modules (e.g. `Solution.lean`).
-/

namespace MMSConjecture

/-- **Tier 0 (Full Manickam–Miklós–Singhi Conjecture, 1988):**
    For all `k ≥ 1` and `n ≥ 4 * k`, `MMSHolds n k`. -/
def MMS_FullConjecture : Prop :=
  ∀ k n : Nat, 1 ≤ k → 4 * k ≤ n → MMSHolds n k

/-- **Tier 1 (World-Record Linear Threshold `n ≥ C * k`):**
    Current published world record is `C = 10^46` (Pokrovskiy, JCTA 2015).
    Any small explicit `C` (e.g. `C ≤ 1000`, `C ≤ 100`, `C ≤ 20`, `C ≤ 8`, `C ≤ 5`)
    is a massive improvement! -/
def MMS_LinearBound (C : Nat) : Prop :=
  ∀ k n : Nat, 1 ≤ k → C * k ≤ n → MMSHolds n k

/-- **Tier 1b (Improved Quadratic Threshold `n ≥ C * k^2` beating `8 * k^2`):** -/
def MMS_QuadBound (C : Nat) : Prop :=
  ∀ k n : Nat, 1 ≤ k → C * k * k ≤ n → MMSHolds n k

/-- **Tier 2 (New Exact Small-`k` Conjecture Cases — `k = 8, 9, 10`):** -/
def MMS_k8 : Prop := ∀ n : Nat, 32 ≤ n → MMSHolds n 8
def MMS_k9 : Prop := ∀ n : Nat, 36 ≤ n → MMSHolds n 9
def MMS_k10 : Prop := ∀ n : Nat, 40 ≤ n → MMSHolds n 10

end MMSConjecture
