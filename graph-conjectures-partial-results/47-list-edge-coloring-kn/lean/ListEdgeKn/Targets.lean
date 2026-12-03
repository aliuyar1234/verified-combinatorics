import ListEdgeKn.Defs

namespace ListEdgeKn

/-!
# Frozen Benchmark Targets — List Edge-Coloring Conjecture for Complete Graphs `K_{2m}` (1975)

DO NOT MODIFY THIS FILE OR `Defs.lean` AFTER THE BASELINE COMMIT.

Conjecture (Vizing 1975 / Bollobás–Harris 1985 — 51 years open):
For every complete graph `K_n`, `χ'_L(K_n) = χ'(K_n)`.
- Odd `n`: `χ'_L(K_n) = n` (Häggkvist & Janssen, 1997).
- Even `n = p + 1` (`p` odd prime): `χ'_L(K_{p+1}) = p` (Schauz, 2014).
- Even `n = p - 1` and `n = 2p` (`p` odd prime): Amir Jafari (August 2026, `arXiv:2608.22895`).

After Jafari (Aug 2026), the **smallest unresolved complete graphs in the world** are:
`K_{50}` (`50 = 7^2 + 1 = 2 · 5^2`), `K_{56}`, `K_{64}` (`2^6`), `K_{76}` (`4 · 19`), `K_{92}` (`4 · 23`), ...
-/

/-- Calibration: `K_4` is 3-edge-choosable. -/
def Target_LEC_K4 : Prop := KnEdgeChoosable 4 3

/-- Calibration: `K_6` is 5-edge-choosable. -/
def Target_LEC_K6 : Prop := KnEdgeChoosable 6 5

/-- Calibration: `K_8` is 7-edge-choosable. -/
def Target_LEC_K8 : Prop := KnEdgeChoosable 8 7

/-- Calibration (Häggkvist–Janssen 1997): every odd `K_{2m+1}` is `(2m+1)`-edge-choosable. -/
def Target_LEC_Odd : Prop :=
  ∀ m : Nat, KnEdgeChoosable (2 * m + 1) (2 * m + 1)

/-- Calibration (Schauz 2014): `K_{p+1}` is `p`-edge-choosable for every odd prime `p`. -/
def Target_LEC_PrimePlusOne : Prop :=
  ∀ p : Nat, IsPrime p → p % 2 = 1 → KnEdgeChoosable (p + 1) p

/-- Calibration (Jafari Aug 2026): `K_{p-1}` is `(p-2)`-edge-choosable for every prime `p ≥ 5`. -/
def Target_LEC_PrimeMinusOne : Prop :=
  ∀ p : Nat, IsPrime p → 5 ≤ p → KnEdgeChoosable (p - 1) (p - 2)

/-- Calibration (Jafari Aug 2026): `K_{2p}` is `(2p-1)`-edge-choosable for every odd prime `p`. -/
def Target_LEC_TwoPrime : Prop :=
  ∀ p : Nat, IsPrime p → p % 2 = 1 → KnEdgeChoosable (2 * p) (2 * p - 1)

/-- **SMALLEST OPEN COMPLETE GRAPH IN THE WORLD:** `K_{50}` (`50 = 7² + 1 = 2 · 5²`). -/
def Target_LEC_K50 : Prop := KnEdgeChoosable 50 49

/-- **SECOND SMALLEST OPEN COMPLETE GRAPH:** `K_{56}`. -/
def Target_LEC_K56 : Prop := KnEdgeChoosable 56 55

/-- **THIRD SMALLEST OPEN COMPLETE GRAPH:** `K_{64}` (`2⁶`). -/
def Target_LEC_K64 : Prop := KnEdgeChoosable 64 63

/-- **OPEN COMPLETE GRAPH:** `K_{76}` (`4 · 19`). -/
def Target_LEC_K76 : Prop := KnEdgeChoosable 76 75

/-- **OPEN COMPLETE GRAPH:** `K_{92}` (`4 · 23`). -/
def Target_LEC_K92 : Prop := KnEdgeChoosable 92 91

/-- **OPEN INFINITE FAMILY:** `K_{p^k + 1}` for odd prime `p`, `k ≥ 1` (covers `K_{50}`, `K_{82}`, `K_{122}`, ...). -/
def Target_LEC_PrimePowerPlusOne : Prop :=
  ∀ (p k : Nat), IsPrime p → p % 2 = 1 → 1 ≤ k → KnEdgeChoosable (p ^ k + 1) (p ^ k)

/-- **OPEN INFINITE FAMILY:** `K_{2 · p^k}` for odd prime `p`, `k ≥ 1` (covers `K_{50}`, `K_{98}`, `K_{162}`, ...). -/
def Target_LEC_TwoPrimePower : Prop :=
  ∀ (p k : Nat), IsPrime p → p % 2 = 1 → 1 ≤ k → KnEdgeChoosable (2 * p ^ k) (2 * p ^ k - 1)

/-- **OPEN INFINITE FAMILY:** `K_{4p}` for odd prime `p` (covers `K_{76}`, `K_{92}`, `K_{116}`, ...). -/
def Target_LEC_FourPrime : Prop :=
  ∀ p : Nat, IsPrime p → p % 2 = 1 → KnEdgeChoosable (4 * p) (4 * p - 1)

/-- **OPEN INFINITE FAMILY:** `K_{2^k}` for `k ≥ 1` (covers `K_{64}`, `K_{128}`, `K_{256}`, ...). -/
def Target_LEC_PowerOfTwo : Prop :=
  ∀ k : Nat, 1 ≤ k → KnEdgeChoosable (2 ^ k) (2 ^ k - 1)

/-- **FULL 51-YEAR-OLD CONJECTURE FOR ALL COMPLETE GRAPHS:** `χ'_L(K_{2m}) = 2m - 1` for all `m ≥ 1`. -/
def Target_LEC_AllEven : Prop :=
  ∀ m : Nat, 1 ≤ m → KnEdgeChoosable (2 * m) (2 * m - 1)

end ListEdgeKn
