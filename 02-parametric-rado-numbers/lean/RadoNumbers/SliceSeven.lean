import RadoNumbers.Conj11Lower
import RadoNumbers.SliceSevenOne
import RadoNumbers.SliceSevenTwo
import RadoNumbers.SliceSevenThree
import RadoNumbers.SliceSevenFour
import RadoNumbers.SliceSevenFive
import RadoNumbers.SliceSevenSix

namespace RadoNumbers

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem small_upper {a : Nat} (h : a=11 ∨ a=12 ∨ a=13) :
    RadoUpperBound3 a 7 7 (a^3+a^2+15*a+1) := by
  rcases h with rfl | rfl | rfl
  · intro col
    apply Classical.byContradiction
    intro hno
    rado_refute hno using (include_str "Certificates/abb_11_7.json")
  · intro col
    apply Classical.byContradiction
    intro hno
    rado_refute hno using (include_str "Certificates/abb_12_7.json")
  · intro col
    apply Classical.byContradiction
    intro hno
    rado_refute hno using (include_str "Certificates/abb_13_7.json")

/-- Exact value on every admissible coefficient of the b=7 slice. -/
theorem exact_abb_b_seven {a : Nat} (ha : 11≤a) (hc : Nat.gcd a 7=1) :
    IsRadoNumber3 a 7 7 (a^3+a^2+15*a+1) := by
  have hle := Nat.mul_le_mul_right a ha
  refine ⟨conjecture_1_1_lower a 7 hc (by decide) (by omega) (by omega),?_⟩
  have hg : Nat.gcd (a%7) 7=1 := by rwa [← Nat.gcd_rec,Nat.gcd_comm]
  have h0 : a%7≠0 := by intro h; rw [h] at hg; contradiction
  have residues : a%7=1 ∨ a%7=2 ∨ a%7=3 ∨ a%7=4 ∨ a%7=5 ∨ a%7=6 := by omega
  rcases residues with h | h | h | h | h | h
  · by_cases enough : 15≤a
    · have eqn : 7*((a-15)/7)+15=a := by omega
      exact eqn ▸ Symbolic.upper_of_forces Symbolic.seven_one_core ((a-15)/7)
    · omega
  · by_cases enough : 16≤a
    · have eqn : 7*((a-16)/7)+16=a := by omega
      exact eqn ▸ Symbolic.upper_of_forces Symbolic.seven_two_core ((a-16)/7)
    · omega
  · by_cases enough : 17≤a
    · have eqn : 7*((a-17)/7)+17=a := by omega
      exact eqn ▸ Symbolic.upper_of_forces Symbolic.seven_three_core ((a-17)/7)
    · omega
  · by_cases enough : 18≤a
    · have eqn : 7*((a-18)/7)+18=a := by omega
      exact eqn ▸ Symbolic.upper_of_forces Symbolic.seven_four_core ((a-18)/7)
    · exact small_upper (by omega)
  · by_cases enough : 19≤a
    · have eqn : 7*((a-19)/7)+19=a := by omega
      exact eqn ▸ Symbolic.upper_of_forces Symbolic.seven_five_core ((a-19)/7)
    · exact small_upper (by omega)
  · by_cases enough : 20≤a
    · have eqn : 7*((a-20)/7)+20=a := by omega
      exact eqn ▸ Symbolic.upper_of_forces Symbolic.seven_six_core ((a-20)/7)
    · exact small_upper (by omega)

end RadoNumbers
