import AharoniBerger.Reserve
import AharoniBerger.Glue

namespace AharoniBerger.Solution

/-- Numeric parameters for the three bisections on each side. -/
private theorem reserve_parameters (n : Nat) (large : 1500000 ≤ n/50) :
    let t := n/50
    let m := 70*t
    let d := t/20
    3*(2*n)*m^2 < t^4 ∧ n < (d+1)*(d+2) ∧
      (∀ inside : Nat, m ≤ 64*inside + 63*t → 2*d+1 ≤ inside) ∧
      (∀ outside : Nat, 3*m ≤ 4*outside + 7*t → n ≤ outside) := by
  let t := n/50
  let d := t/20
  change 3*(2*n)*(70*t)^2 < t^4 ∧ n < (d+1)*(d+2) ∧
      (∀ inside : Nat, 70*t ≤ 64*inside + 63*t → 2*d+1 ≤ inside) ∧
      (∀ outside : Nat, 3*(70*t) ≤ 4*outside + 7*t → n ≤ outside)
  have hnt : 6*n ≤ 301*t := by dsimp [t]; omega
  have ht : 1474900 < t := by dsimp [t]; omega
  have hp : 0 < t^3 := Nat.pow_pos (by omega)
  constructor
  · calc
      3*(2*n)*(70*t)^2 = (6*n)*(70*t)^2 := by rw [← Nat.mul_assoc]
      _ ≤ (301*t)*(70*t)^2 := Nat.mul_le_mul_right _ hnt
      _ = 1474900*(t^3) := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        ac_nf
      _ < t*(t^3) := Nat.mul_lt_mul_of_pos_right ht hp
      _ = t^4 := by exact Nat.pow_succ'.symm
  constructor
  · have low : 1001 ≤ d+2 := by dsimp [d,t]; omega
    have scale := Nat.mul_le_mul_left (d+1) low
    have : n < (d+1)*1001 := by dsimp [d,t]; omega
    omega
  constructor <;> intro x h <;> dsimp [d,t] at * <;> omega

/-- An explicit linear bound, obtained from a balanced reserve and an outside
matching missing at most one twentieth of the discrepancy parameter. -/
theorem ab_seven_fifths (n : Nat) : AharoniBergerAt n (7*n/5 + 45000000) := by
  by_cases large : 1500000 ≤ n/50
  · apply ab_mono (m := 70*(n/50)) (by omega)
    intro L R F
    obtain ⟨room, deficiency, enoughIn, enoughOut⟩ := reserve_parameters n large
    obtain ⟨l, r, size⟩ := Reserve.exists_reserve F room
    exact rainbow_of_reservoir F _ deficiency l r
      (fun c => enoughOut _ (size c).2) (fun c => enoughIn _ (size c).1)
  · exact ab_greedy (by omega)

/-- The slope is strictly smaller than three halves. -/
theorem ab_beat_3half : Target_AB_Beat_3Half :=
  ⟨7, 5, 45000000, by decide, by decide, fun n _ => ab_seven_fifths n⟩

end AharoniBerger.Solution
