import RamseyMult.Defs

namespace RamseyMult

/-- Calibration milestone (Thomason 1989 — disproving Erdős 1962): `c₄ < 1/32`. -/
def Target_Beat_Erdos_K4 : Prop :=
  ∃ p q : Nat, 0 < q ∧ p * 32 < q ∧ RamseyMultUpper4 p q

/-- Calibration milestone (Thomason 1989 — disproving Erdős 1962): `c₅ < 1/512`. -/
def Target_Beat_Erdos_K5 : Prop :=
  ∃ p q : Nat, 0 < q ∧ p * 512 < q ∧ RamseyMultUpper5 p q

/-- **ALL-TIME WORLD RECORD TARGET (`c₄`):**
    Strictly beat Parczyk–Pokutta–Spiegel–Szabó (FoCM 2025, `arXiv:2206.04036` Thm 1.1):
    `c₄ ≤ 4551721 / (2^24 * 3^2) = 4551721 / 150994944 ≈ 0.030144857`. -/
def Target_Beat_Parczyk2025_K4 : Prop :=
  ∃ p q : Nat, 0 < q ∧ p * 150994944 < 4551721 * q ∧ RamseyMultUpper4 p q

/-- Stretch `c₄` target: `c₄ ≤ 301 / 10000 = 0.0301`. -/
def Target_K4_Below_00301 : Prop :=
  RamseyMultUpper4 301 10000

/-- Mega-stretch `c₄` target: `c₄ ≤ 3 / 100 = 0.0300`. -/
def Target_K4_Below_00300 : Prop :=
  RamseyMultUpper4 3 100

/-- **ALL-TIME WORLD RECORD TARGET (`c₅`):**
    Strictly beat Parczyk–Pokutta–Spiegel–Szabó (FoCM 2025, `arXiv:2206.04036` Thm 1.2):
    `c₅ ≤ 2320651 / (2^24 * 3^4) = 2320651 / 1358954496 ≈ 0.001707674`. -/
def Target_Beat_Parczyk2025_K5 : Prop :=
  ∃ p q : Nat, 0 < q ∧ p * 1358954496 < 2320651 * q ∧ RamseyMultUpper5 p q

/-- Stretch `c₅` target: `c₅ ≤ 17 / 10000 = 0.00170`. -/
def Target_K5_Below_00170 : Prop :=
  RamseyMultUpper5 17 10000

/-- Mega-stretch `c₅` target: `c₅ ≤ 168 / 100000 = 0.00168`. -/
def Target_K5_Below_00168 : Prop :=
  RamseyMultUpper5 168 100000

end RamseyMult
