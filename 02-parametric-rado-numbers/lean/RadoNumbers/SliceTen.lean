import RadoNumbers.Conj11Lower
import RadoNumbers.SliceTenOne
import RadoNumbers.SliceTenThree
import RadoNumbers.SliceTenSeven
import RadoNumbers.SliceTenNine

namespace RadoNumbers

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem small_upper {a : Nat} (h : a=17 ∨ a=19) :
    RadoUpperBound3 a 10 10 (a^3+a^2+21*a+1) := by
  rcases h with rfl | rfl
  · intro col
    apply Classical.byContradiction
    intro hno
    rado_refute hno using (include_str "Certificates/abb_17_10.json")
  · intro col
    apply Classical.byContradiction
    intro hno
    rado_refute hno using (include_str "Certificates/abb_19_10.json")

/-- Exact value on every admissible coefficient of the b=10 slice. -/
theorem exact_abb_b_ten {a : Nat} (ha : 17≤a) (hc : Nat.gcd a 10=1) :
    IsRadoNumber3 a 10 10 (a^3+a^2+21*a+1) := by
  have hle := Nat.mul_le_mul_right a ha
  refine ⟨conjecture_1_1_lower a 10 hc (by decide) (by omega) (by omega),?_⟩
  have hg : Nat.gcd (a%10) 10=1 := by rwa [← Nat.gcd_rec,Nat.gcd_comm]
  have h0 : a%10≠0 := by intro h; rw [h] at hg; contradiction
  have h2 : a%10≠2 := by intro h; rw [h] at hg; contradiction
  have h4 : a%10≠4 := by intro h; rw [h] at hg; contradiction
  have h5 : a%10≠5 := by intro h; rw [h] at hg; contradiction
  have h6 : a%10≠6 := by intro h; rw [h] at hg; contradiction
  have h8 : a%10≠8 := by intro h; rw [h] at hg; contradiction
  have residues : a%10=1 ∨ a%10=3 ∨ a%10=7 ∨ a%10=9 := by omega
  rcases residues with h | h | h | h
  · by_cases enough : 21≤a
    · have eqn : 10*((a-21)/10)+21=a := by omega
      exact eqn ▸ Symbolic.upper_of_forces Symbolic.ten_one_core ((a-21)/10)
    · omega
  · by_cases enough : 23≤a
    · have eqn : 10*((a-23)/10)+23=a := by omega
      exact eqn ▸ Symbolic.upper_of_forces Symbolic.ten_three_core ((a-23)/10)
    · omega
  · by_cases enough : 27≤a
    · have eqn : 10*((a-27)/10)+27=a := by omega
      exact eqn ▸ Symbolic.upper_of_forces Symbolic.ten_seven_core ((a-27)/10)
    · exact small_upper (by omega)
  · by_cases enough : 29≤a
    · have eqn : 10*((a-29)/10)+29=a := by omega
      exact eqn ▸ Symbolic.upper_of_forces Symbolic.ten_nine_core ((a-29)/10)
    · exact small_upper (by omega)

end RadoNumbers
