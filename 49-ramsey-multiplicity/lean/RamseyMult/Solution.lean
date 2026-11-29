import RamseyMult.Defs
import RamseyMult.Targets
import RamseyMult.Blowup
import RamseyMult.LiftCount
import RamseyMult.ClebschCount
import RamseyMult.Incidence

namespace RamseyMult.Solution

/-- Trivial sanity check: for `n = 4`, the constant coloring has `monoK4Count = 1 = choose4 4`. -/
theorem sanity_k4_const : monoK4Count 4 (fun _ _ => true) = choose4 4 := by
  decide


private theorem rescale {A B a b x y : Nat} (hB : 0 < B)
    (h : B * x ≤ A * y) (hr : A * b ≤ a * B) : b * x ≤ a * y := by
  apply Nat.le_of_mul_le_mul_left _ hB
  calc
    B * (b * x) = b * (B * x) := Nat.mul_left_comm ..
    _ ≤ b * (A * y) := Nat.mul_le_mul_left _ h
    _ = (A * b) * y := by ac_rfl
    _ ≤ (a * B) * y := Nat.mul_le_mul_right y hr
    _ = B * (a * y) := by ac_rfl

set_option maxRecDepth 10000 in
/-- Formal evaluation of the compact Clebsch construction of Van Seters and Jothimani. -/
theorem clebsch_k4 : RamseyMultUpper4 1013294255057839 33620705806123008 := by
  apply Blowup.upper4_of_finite (by decide)
  intro n _
  have bounded (x y) : Cayley.weight x y ≤ 41 := by
    unfold Cayley.weight Cayley.entry; dsimp only
    repeat' first | split | decide
  obtain ⟨c, hs, hc⟩ := Four.exists_coloring_le_graphon 192 41 (by decide) (by decide)
    Cayley.weight (fun x _ y _ => bounded x y) n
  rw [show (fun x y => 41 - Cayley.weight x y) = Cayley.blue from rfl] at hc
  rw [Cayley.red_pinned, Cayley.blue_pinned, Cayley.rooted_red, Cayley.rooted_blue,
    Nat.mul_comm (Four.choose4 n)] at hc
  exact ⟨c, hs, rescale (by decide) hc (by decide)⟩

theorem beat_erdos_k4 : Target_Beat_Erdos_K4 :=
  ⟨_, _, by decide, by decide, clebsch_k4⟩

theorem beat_parczyk_k4 : Target_Beat_Parczyk2025_K4 :=
  ⟨_, _, by decide, by decide, clebsch_k4⟩

private theorem lift_upper (p q : Nat) (hq : 0 < q)
    (hr : 3199564424160252879585802534780928 * q ≤ p * (188 ^ 10 * 512 ^ 5)) :
    RamseyMultUpper5 p q := by
  apply Blowup.upper5_of_finite hq
  intro n _
  obtain ⟨c, hs, hc⟩ := ErdosC89b.exists_coloring_le_graphon 512 188 (by decide) (by decide)
    ErdosC89b.R512 (fun x _ y _ => ErdosC89b.R512_le x y) n
  change 188 ^ 10 * 512 ^ 5 * _ ≤ _ * (ErdosC89b.homK5 _ _ + ErdosC89b.homK5 _ _) at hc
  rw [show (188 : Nat) = ErdosC89b.D_DEN from rfl, ErdosC89b.homK5_R512_total, Nat.mul_comm (ErdosC89b.choose5 n)] at hc
  exact ⟨c, hs, rescale (B := 188 ^ 10 * 512 ^ 5) (by decide) hc hr⟩

/-- The 512-part sign lift at probability 123/188. -/
theorem lift_k5 : RamseyMultUpper5 38166257399267207 23148188657298440192 :=
  lift_upper _ _ (by decide) (by decide)

theorem beat_erdos_k5 : Target_Beat_Erdos_K5 :=
  ⟨_, _, by decide, by decide, lift_k5⟩

theorem beat_parczyk_k5 : Target_Beat_Parczyk2025_K5 :=
  ⟨_, _, by decide, by decide, lift_k5⟩

theorem k5_below_00170 : Target_K5_Below_00170 := lift_upper _ _ (by decide) (by decide)
theorem k5_below_00168 : Target_K5_Below_00168 := lift_upper _ _ (by decide) (by decide)

theorem beats_november_27_lift :
    38166257399267207 * 38208246329257435856896 <
      62996970773869175491 * 23148188657298440192 := by decide

end RamseyMult.Solution
