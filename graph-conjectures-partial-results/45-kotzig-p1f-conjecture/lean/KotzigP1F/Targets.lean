import KotzigP1F.Defs

namespace KotzigP1F

/-!
# Frozen Benchmark Targets — Kotzig's Perfect 1-Factorization Conjecture (1963)

DO NOT MODIFY THIS FILE OR `Defs.lean` AFTER THE BASELINE COMMIT.

Conjecture (Anton Kotzig, 1963 — 63 years open):
For every `n ≥ 2`, the complete graph `K_{2n}` admits a **perfect 1-factorization** (P1F):
a decomposition into `2n - 1` perfect matchings such that the union of any two distinct
matchings is a single Hamiltonian cycle of length `2n`.

Since David A. Pike settled `K_{56}` (2019), **`K_{64}` (`n = 32`) is the smallest open
order in the entire world**. Other historically open orders up to 100 include
`K_{66}` (`n = 33`), `K_{70}` (`n = 35`), `K_{76}` (`n = 38`), `K_{78}` (`n = 39`),
`K_{88}` (`n = 44`), `K_{96}` (`n = 48`), and `K_{100}` (`n = 50`).
-/

/-- Calibration: `K_4` (`n = 2`). -/
def Target_P1F_K4 : Prop := HasP1F 2

/-- Calibration: `K_6` (`n = 3`). -/
def Target_P1F_K6 : Prop := HasP1F 3

/-- Calibration: `K_8` (`n = 4`). -/
def Target_P1F_K8 : Prop := HasP1F 4

/-- Calibration: `K_{16}` (`n = 8`, smallest sporadic non-`GK`/non-`GA` order, Anderson 1973). -/
def Target_P1F_K16 : Prop := HasP1F 8

/-- Classic infinite family `GK_{p+1}` (Kotzig 1963): `K_{p+1}` has a P1F for every odd prime `p`. -/
def Target_P1F_GK_Prime : Prop :=
  ∀ p : Nat, IsPrime p → p % 2 = 1 → HasP1F ((p + 1) / 2)

/-- Classic infinite family `GA_{2p}` (Anderson / Nakamura 1973): `K_{2p}` has a P1F for every odd prime `p`. -/
def Target_P1F_GA_Prime : Prop :=
  ∀ p : Nat, IsPrime p → p % 2 = 1 → HasP1F p

/-- **THE SMALLEST OPEN ORDER IN THE WORLD (63 YEARS OPEN!):** `K_{64}` (`n = 32`). -/
def Target_P1F_K64 : Prop := HasP1F 32

/-- **OPEN ORDER:** `K_{66}` (`n = 33`). -/
def Target_P1F_K66 : Prop := HasP1F 33

/-- **OPEN ORDER:** `K_{70}` (`n = 35`). -/
def Target_P1F_K70 : Prop := HasP1F 35

/-- **OPEN ORDER:** `K_{76}` (`n = 38`). -/
def Target_P1F_K76 : Prop := HasP1F 38

/-- **OPEN ORDER:** `K_{78}` (`n = 39`). -/
def Target_P1F_K78 : Prop := HasP1F 39

/-- **OPEN ORDER:** `K_{88}` (`n = 44`). -/
def Target_P1F_K88 : Prop := HasP1F 44

/-- **OPEN ORDER:** `K_{96}` (`n = 48`). -/
def Target_P1F_K96 : Prop := HasP1F 48

/-- **OPEN ORDER:** `K_{100}` (`n = 50`). -/
def Target_P1F_K100 : Prop := HasP1F 50

/-- Full Kotzig Perfect 1-Factorization Conjecture (1963): `∀ n ≥ 2, HasP1F n`. -/
def Target_P1F_All : Prop := ∀ n : Nat, 2 ≤ n → HasP1F n

end KotzigP1F
