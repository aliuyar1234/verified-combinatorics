import VertexFolkman.Defs

namespace VertexFolkman

/-- Calibration milestone (Piwakowski–Radziszowski–Urbański 1999): `F_v(3, 3; 4) ≤ 14`. -/
def Target_Fv334_Le14 : Prop :=
  Fv334Upper 14

/-- **HEADLINE 13-YEAR WORLD RECORD TARGET (`F_v(3, 3, 3; 4)`):**
    Strictly beat Deng–Liang–Shao–Xu (2013)'s record `F_v(3, 3, 3; 4) ≤ 66`. -/
def Target_Fv3334_Beat66 : Prop :=
  ∃ n : Nat, n < 66 ∧ Fv3334Upper n

/-- Stretch target: `F_v(3, 3, 3; 4) ≤ 60`. -/
def Target_Fv3334_Le60 : Prop :=
  ∃ n : Nat, n ≤ 60 ∧ Fv3334Upper n

/-- Mega-stretch target: `F_v(3, 3, 3; 4) ≤ 55`. -/
def Target_Fv3334_Le55 : Prop :=
  ∃ n : Nat, n ≤ 55 ∧ Fv3334Upper n

/-- Ultra-stretch target: `F_v(3, 3, 3; 4) ≤ 50`. -/
def Target_Fv3334_Le50 : Prop :=
  ∃ n : Nat, n ≤ 50 ∧ Fv3334Upper n

/-- **HEADLINE 16-YEAR WORLD RECORD TARGET (`F_v(4, 4; 5)`):**
    Strictly beat Xu–Luo–Shao (2010)'s record `F_v(4, 4; 5) ≤ 23`. -/
def Target_Fv445_Beat23 : Prop :=
  ∃ n : Nat, n < 23 ∧ Fv445Upper n

/-- Concrete target: `F_v(4, 4; 5) ≤ 22`. -/
def Target_Fv445_Le22 : Prop :=
  Fv445Upper 22

/-- Stretch target: `F_v(4, 4; 5) ≤ 21`. -/
def Target_Fv445_Le21 : Prop :=
  Fv445Upper 21

/-- Mega-stretch target: `F_v(4, 4; 5) ≤ 20`. -/
def Target_Fv445_Le20 : Prop :=
  Fv445Upper 20

end VertexFolkman
