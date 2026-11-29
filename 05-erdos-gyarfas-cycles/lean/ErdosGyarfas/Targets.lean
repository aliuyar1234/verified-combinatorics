import ErdosGyarfas.Defs

/-!
FROZEN TARGET SPECIFICATIONS FOR THE ERDŐS–GYÁRFÁS CONJECTURE (ERDŐS PROBLEM #64, 1995).
DO NOT MODIFY THIS FILE OR `Defs.lean`.
Keep this file `sorry`-free; proofs belong in separate modules (e.g. `Solution.lean`).
-/

namespace ErdosGyarfas

/-- Shauger (1998) for `m = 3`: every claw-free graph with minimum degree `≥ 4` has a `2^k`-cycle. -/
def Target_ClawFree_MinDeg4 : Prop :=
  ∀ (n : Nat) (_ : 0 < n) (G : FinGraph n), G.IsClawFree → G.MinDegAtLeast 4 → G.HasPow2Cycle

/-- Open without planarity: every cubic claw-free graph has a `2^k`-cycle. -/
def Target_CubicClawFree : Prop :=
  ∀ (n : Nat) (_ : 0 < n) (G : FinGraph n), G.IsCubic → G.IsClawFree → G.HasPow2Cycle

/-- Open (Hobbs's problem, 25+ years): every claw-free graph with `δ ≥ 3` has a `2^k`-cycle. -/
def Target_ClawFree : Prop :=
  ∀ (n : Nat) (_ : 0 < n) (G : FinGraph n), G.IsClawFree → G.MinDegAtLeast 3 → G.HasPow2Cycle

/-- Carr (2026): every diameter-2 graph with `δ ≥ 3` has a `2^k`-cycle (in fact `C_4` or `C_8`). -/
def Target_Diam2 : Prop :=
  ∀ (n : Nat) (_ : 0 < n) (G : FinGraph n), G.HasDiamAtMost2 → G.MinDegAtLeast 3 → G.HasPow2Cycle

/-- Open: every diameter-3 graph with `δ ≥ 3` has a `2^k`-cycle. -/
def Target_Diam3 : Prop :=
  ∀ (n : Nat) (_ : 0 < n) (G : FinGraph n), G.HasDiamAtMost3 → G.MinDegAtLeast 3 → G.HasPow2Cycle

/-- Open world record (beats Hegde–Sandeep–Shashank 2025 `P_{13}`-free): every `P_{14}`-free graph with `δ ≥ 3` has a `2^k`-cycle. -/
def Target_P14Free : Prop :=
  ∀ (n : Nat) (_ : 0 < n) (G : FinGraph n), G.IsPkFree 14 → G.MinDegAtLeast 3 → G.HasPow2Cycle

/-- Parametric degree-3 fraction bound on minimal counterexamples (Ducoffe–Dumitru Sep 2026 proved `p/q = 2/3`). -/
def Target_MinCounterexample_Deg3Frac (p q : Nat) : Prop :=
  ∀ (n : Nat) (G : FinGraph n), G.IsMinimalEGCounterexample → p * n < q * G.deg3Count

/-- Full Erdős–Gyárfás Conjecture (Erdős Problem #64, 1995): every graph with `δ ≥ 3` has a `2^k`-cycle. -/
def Target_ErdosGyarfas : Prop :=
  ∀ (n : Nat) (_ : 0 < n) (G : FinGraph n), G.MinDegAtLeast 3 → G.HasPow2Cycle

end ErdosGyarfas
