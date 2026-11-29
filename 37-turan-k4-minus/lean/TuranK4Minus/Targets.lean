import TuranK4Minus.Defs

/-!
# Frozen Targets for the Turán Density π(K₄⁽³⁾⁻)

DO NOT MODIFY THIS FILE.
Keep this file `sorry`-free; proofs belong in separate modules (e.g. `Solution.lean`).
-/

namespace TuranK4Minus

/-- **Exact All-Orders Turán Density Upper Bound `π(K₄⁽³⁾⁻) ≤ p / q`:**
Because `K₄⁽³⁾⁻`-freeness is closed under arbitrary vertex blowups, the asymptotic
Turán density satisfies `π(K₄⁽³⁾⁻) ≤ p / q` if and only if every finite `K₄⁽³⁾⁻`-free
3-uniform hypergraph `H` on `n` vertices satisfies `q * orderedEdgeCount H ≤ p * n^3`. -/
def Target_Turan_K4Minus (p q : Nat) : Prop :=
  ∀ (n : Nat) (H : Hypergraph3 n),
    H.K4MinusFree → q * H.orderedEdgeCount ≤ p * (n * n * n)

/-- **Standard Asymptotic Turán Density Upper Bound `π(K₄⁽³⁾⁻) ≤ p / q`:**
For every rational `a / b > p / q`, every sufficiently large `K₄⁽³⁾⁻`-free 3-graph `H`
has `b * orderedEdgeCount H ≤ a * n(n-1)(n-2)`. (Direct corollary of `Target_Turan_K4Minus`.) -/
def Target_Turan_K4Minus_Asymptotic (p q : Nat) : Prop :=
  ∀ (a b : Nat), 0 < b → p * b < a * q →
    ∃ N : Nat, ∀ (n : Nat), N ≤ n → ∀ (H : Hypergraph3 n),
      H.K4MinusFree → b * H.orderedEdgeCount ≤ a * (n * (n - 1) * (n - 2))

/-- **HEADLINE 13-YEAR ALL-TIME WORLD RECORD TARGET (Beat Falgas-Ravry & Vaughan 2013: 0.286889):**
Prove `π(K₄⁽³⁾⁻) ≤ p / q` for an exact rational `p / q < 286889 / 1000000`. -/
def Target_Beat_FRV2013 : Prop :=
  ∃ p q : Nat, 0 < q ∧ 1000000 * p < 286889 * q ∧ Target_Turan_K4Minus p q

/-- **42-YEAR-OLD OPEN CONJECTURE (Frankl–Füredi 1984 / Mubayi): `π(K₄⁽³⁾⁻) ≤ 2 / 7`:** -/
abbrev Target_Turan_K4Minus_Exact : Prop := Target_Turan_K4Minus 2 7

end TuranK4Minus
