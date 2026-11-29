import RadoNumbers.Conj11Lower
import RadoNumbers.SliceEightOne
import RadoNumbers.SliceEightThree
import RadoNumbers.SliceEightFive
import RadoNumbers.SliceEightSeven

namespace RadoNumbers

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem small_upper {a : Nat} (h : a=13 ∨ a=15) :
    RadoUpperBound3 a 8 8 (a^3+a^2+17*a+1) := by
  rcases h with rfl | rfl
  · intro col
    apply Classical.byContradiction
    intro hno
    rado_refute hno using (include_str "Certificates/abb_13_8.json")
  · intro col
    apply Classical.byContradiction
    intro hno
    rado_refute hno using (include_str "Certificates/abb_15_8.json")

/-- Exact value on every admissible coefficient of the b=8 slice. -/
theorem exact_abb_b_eight {a : Nat} (ha : 13≤a) (hc : Nat.gcd a 8=1) :
    IsRadoNumber3 a 8 8 (a^3+a^2+17*a+1) := by
  have hle := Nat.mul_le_mul_right a ha
  refine ⟨conjecture_1_1_lower a 8 hc (by decide) (by omega) (by omega),?_⟩
  have hg : Nat.gcd (a%8) 8=1 := by rwa [← Nat.gcd_rec,Nat.gcd_comm]
  have h0 : a%8≠0 := by intro h; rw [h] at hg; contradiction
  have h2 : a%8≠2 := by intro h; rw [h] at hg; contradiction
  have h4 : a%8≠4 := by intro h; rw [h] at hg; contradiction
  have h6 : a%8≠6 := by intro h; rw [h] at hg; contradiction
  have residues : a%8=1 ∨ a%8=3 ∨ a%8=5 ∨ a%8=7 := by omega
  rcases residues with h | h | h | h
  · by_cases enough : 17≤a
    · have eqn : 8*((a-17)/8)+17=a := by omega
      exact eqn ▸ Symbolic.upper_of_forces Symbolic.eight_one_core ((a-17)/8)
    · omega
  · by_cases enough : 19≤a
    · have eqn : 8*((a-19)/8)+19=a := by omega
      exact eqn ▸ Symbolic.upper_of_forces Symbolic.eight_three_core ((a-19)/8)
    · omega
  · by_cases enough : 21≤a
    · have eqn : 8*((a-21)/8)+21=a := by omega
      exact eqn ▸ Symbolic.upper_of_forces Symbolic.eight_five_core ((a-21)/8)
    · exact small_upper (by omega)
  · by_cases enough : 23≤a
    · have eqn : 8*((a-23)/8)+23=a := by omega
      exact eqn ▸ Symbolic.upper_of_forces Symbolic.eight_seven_core ((a-23)/8)
    · exact small_upper (by omega)

end RadoNumbers
