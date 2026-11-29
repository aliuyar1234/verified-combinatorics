import AntimagicTrees.Defs

/-!
Exact formal target theorems for Problem 04:
1. Completing Hartsfield–Ringel's Antimagic Trees Conjecture for ALL trees (odd AND even order)
   with at most 2 vertices of degree 2 (closing the even-order gap left by Meng, Aug 2026).
2. Extending Lee's 1989 Edge-Graceful Trees Conjecture beyond Meng (Aug 2026) from ≤ 2 to ≤ 3
   vertices of degree 2 (for all odd-order trees).

Keep this file `sorry`-free; proofs belong in separate modules (e.g. `Solution.lean`).
-/

namespace AntimagicTrees

/-- **Target 1 (Completes ALL Orders for ≤ 2 Degree-2 Vertices — Antimagic):**
    Every tree of order `n ≥ 3` (odd OR even) with at most 2 vertices of degree 2 is antimagic. -/
def Target_AllTrees_AtMostTwoDeg2 : Prop :=
  ∀ (n : Nat), 3 ≤ n → ∀ (T : FinTree n), T.deg2Count ≤ 2 → IsAntimagic T

/-- **Target 1b (The Exact Open Half of Target 1 — Even Order with ≤ 2 Degree-2 Vertices):** -/
def Target_EvenTrees_AtMostTwoDeg2 : Prop :=
  ∀ (n : Nat), 4 ≤ n → n % 2 = 0 → ∀ (T : FinTree n), T.deg2Count ≤ 2 → IsAntimagic T

/-- **Target 2 (Beats Meng Aug 2026 on Lee's 1989 Conjecture — Odd Order with ≤ 3 Deg-2):**
    Every tree of odd order `n ≥ 1` with at most 3 vertices of degree 2 is edge-graceful. -/
def Target_OddTrees_AtMostThreeDeg2 : Prop :=
  ∀ (n : Nat), 1 ≤ n → n % 2 = 1 → ∀ (T : FinTree n), T.deg2Count ≤ 3 → IsEdgeGraceful T

/-- **Target 3 (All Trees with ≤ 3 Degree-2 Vertices Are Antimagic):** -/
def Target_AllTrees_AtMostThreeDeg2 : Prop :=
  ∀ (n : Nat), 3 ≤ n → ∀ (T : FinTree n), T.deg2Count ≤ 3 → IsAntimagic T

/-- **Baseline Reference (Meng Aug 2026, formalized cleanly in Lean 4):**
    Every tree of odd order with at most 2 vertices of degree 2 is edge-graceful. -/
def Target_Meng2026_OddAtMostTwoDeg2 : Prop :=
  ∀ (n : Nat), 1 ≤ n → n % 2 = 1 → ∀ (T : FinTree n), T.deg2Count ≤ 2 → IsEdgeGraceful T

end AntimagicTrees
