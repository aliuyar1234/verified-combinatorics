import GrahamPebbling.Defs

/-!
# Frozen Targets for Graham's Pebbling Conjecture (1989)

DO NOT MODIFY THIS FILE.
Keep this file `sorry`-free; proofs / disproofs belong in separate modules (e.g. `Solution.lean`).
-/

namespace GrahamPebbling

/-- **HEADLINE 37-YEAR-OLD OPEN CONJECTURE — Graham's Pebbling Conjecture (1989):**
For all finite nonempty connected simple graphs `G` and `H`,
`π(G □ H) ≤ π(G) * π(H)`.
Equivalently, whenever `π(G) ≤ p` and `π(H) ≤ q`, we have `π(G □ H) ≤ p * q`. -/
def Target_GrahamPebbling : Prop :=
  ∀ (n m p q : Nat) (G : FinGraph n) (H : FinGraph m),
    0 < n → 0 < m → G.Connected → H.Connected →
    G.PebblingLe p → H.PebblingLe q → (G.cartesianProd H).PebblingLe (p * q)

/-- **HEADLINE 35-YEAR-OLD OPEN TEST CASE — All Class-0 8-Vertex Products (including ALL Lemke Squares `L_i □ L_j`):**
Every pair of connected 8-vertex graphs with `π(G) ≤ 8` and `π(H) ≤ 8` satisfies
`π(G □ H) ≤ 64`. (In particular, settles `π(L □ L) = 64` for all three minimal 8-vertex
Lemke graphs `L₁, L₂, L₃` and all their cross-products!) -/
def Target_GrahamPebbling_Class0_Order8 : Prop :=
  ∀ (G H : FinGraph 8),
    G.Connected → H.Connected →
    G.PebblingLe 8 → H.PebblingLe 8 → (G.cartesianProd H).PebblingLe 64

/-- **OPEN FRONTIER — All Connected Order-8 × Order-8 Products:**
Every pair of connected 8-vertex graphs satisfies Graham's Conjecture. -/
def Target_GrahamPebbling_Order8 : Prop :=
  ∀ (p q : Nat) (G H : FinGraph 8),
    G.Connected → H.Connected →
    G.PebblingLe p → H.PebblingLe q → (G.cartesianProd H).PebblingLe (p * q)

end GrahamPebbling
