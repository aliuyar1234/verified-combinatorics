import GracefulTrees.Defs

/-!
Exact formal target theorems for Problem 08:
The Graceful Tree Conjecture (Rosa, 1967) and Bermond's Lobster Conjecture (1979).

Keep this file `sorry`-free; proofs belong in separate modules (e.g. `Solution.lean`).
-/

namespace GracefulTrees

/-- **Target 1a (All 5-Legged Spiders):** Every spider with at most 5 leaves is graceful. -/
def Target_FiveLegSpiders : Prop :=
  ∀ (n : Nat), 1 ≤ n → ∀ (T : FinTree n), T.IsSpider → T.leafCount ≤ 5 → IsGraceful T

/-- **Target 1 (44-Year-Old Record Breaker — All Trees with ≤ 5 Leaves):**
    Beats Huang–Kotzig–Rosa (1982, ≤ 4 leaves). -/
def Target_FiveLeafTrees : Prop :=
  ∀ (n : Nat), 1 ≤ n → ∀ (T : FinTree n), T.leafCount ≤ 5 → IsGraceful T

/-- **Target 2 (Beats the 2026 Subcubic Δ ≤ 3 Lobster Proof):**
    Every lobster with maximum degree ≤ 4 is graceful. -/
def Target_MaxDegFourLobsters : Prop :=
  ∀ (n : Nat), 1 ≤ n → ∀ (T : FinTree n), T.IsLobster → T.MaxDegLe 4 → IsGraceful T

/-- **Target 2b (Bermond's 1979 Conjecture — ALL Lobsters):**
    Every lobster is graceful. -/
def Target_AllLobsters : Prop :=
  ∀ (n : Nat), 1 ≤ n → ∀ (T : FinTree n), T.IsLobster → IsGraceful T

/-- **Target 3 (25-Year-Old Record Breaker — Diameter ≤ 6 Trees):**
    Beats Hrnčiar–Haviar (2001, diameter ≤ 5). -/
def Target_DiameterSixTrees : Prop :=
  ∀ (n : Nat), 1 ≤ n → ∀ (T : FinTree n), T.DiameterLe 6 → IsGraceful T

/-- **Tier 0 (Full Graceful Tree Conjecture, Rosa 1967):**
    Every finite tree on `n ≥ 1` vertices is graceful. -/
def Target_GracefulTreeConjecture : Prop :=
  ∀ (n : Nat), 1 ≤ n → ∀ (T : FinTree n), IsGraceful T

end GracefulTrees
