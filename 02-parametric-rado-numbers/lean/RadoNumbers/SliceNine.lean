import RadoNumbers.Conj11Lower
import RadoNumbers.SliceNineOne
import RadoNumbers.SliceNineTwo
import RadoNumbers.SliceNineFour
import RadoNumbers.SliceNineFive
import RadoNumbers.SliceNineSeven
import RadoNumbers.SliceNineEight

namespace RadoNumbers

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem small_upper {a : Nat} (h : a=14 ∨ a=16 ∨ a=17) :
    RadoUpperBound3 a 9 9 (a^3+a^2+19*a+1) := by
  rcases h with rfl | rfl | rfl
  · intro col
    apply Classical.byContradiction
    intro hno
    rado_refute hno using (include_str "Certificates/abb_14_9.json")
  · intro col
    apply Classical.byContradiction
    intro hno
    rado_refute hno using (include_str "Certificates/abb_16_9.json")
  · intro col
    apply Classical.byContradiction
    intro hno
    rado_refute hno using (include_str "Certificates/abb_17_9.json")

/-- Exact value on every admissible coefficient of the b=9 slice. -/
theorem exact_abb_b_nine {a : Nat} (ha : 14≤a) (hc : Nat.gcd a 9=1) :
    IsRadoNumber3 a 9 9 (a^3+a^2+19*a+1) := by
  have hle := Nat.mul_le_mul_right a ha
  refine ⟨conjecture_1_1_lower a 9 hc (by decide) (by omega) (by omega),?_⟩
  have hg : Nat.gcd (a%9) 9=1 := by rwa [← Nat.gcd_rec,Nat.gcd_comm]
  have h0 : a%9≠0 := by intro h; rw [h] at hg; contradiction
  have h3 : a%9≠3 := by intro h; rw [h] at hg; contradiction
  have h6 : a%9≠6 := by intro h; rw [h] at hg; contradiction
  have residues : a%9=1 ∨ a%9=2 ∨ a%9=4 ∨ a%9=5 ∨ a%9=7 ∨ a%9=8 := by omega
  rcases residues with h | h | h | h | h | h
  · by_cases enough : 19≤a
    · have eqn : 9*((a-19)/9)+19=a := by omega
      exact eqn ▸ Symbolic.upper_of_forces Symbolic.nine_one_core ((a-19)/9)
    · omega
  · by_cases enough : 20≤a
    · have eqn : 9*((a-20)/9)+20=a := by omega
      exact eqn ▸ Symbolic.upper_of_forces Symbolic.nine_two_core ((a-20)/9)
    · omega
  · by_cases enough : 22≤a
    · have eqn : 9*((a-22)/9)+22=a := by omega
      exact eqn ▸ Symbolic.upper_of_forces Symbolic.nine_four_core ((a-22)/9)
    · omega
  · by_cases enough : 23≤a
    · have eqn : 9*((a-23)/9)+23=a := by omega
      exact eqn ▸ Symbolic.upper_of_forces Symbolic.nine_five_core ((a-23)/9)
    · exact small_upper (by omega)
  · by_cases enough : 25≤a
    · have eqn : 9*((a-25)/9)+25=a := by omega
      exact eqn ▸ Symbolic.upper_of_forces Symbolic.nine_seven_core ((a-25)/9)
    · exact small_upper (by omega)
  · by_cases enough : 26≤a
    · have eqn : 9*((a-26)/9)+26=a := by omega
      exact eqn ▸ Symbolic.upper_of_forces Symbolic.nine_eight_core ((a-26)/9)
    · exact small_upper (by omega)

end RadoNumbers
