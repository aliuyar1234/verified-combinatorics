import RadoNumbers.Conj11Lower
import RadoNumbers.SliceSixOne
import RadoNumbers.SliceSixFive

namespace RadoNumbers

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem small_upper {a : Nat} (h : a=11) :
    RadoUpperBound3 a 6 6 (a^3+a^2+13*a+1) := by
  subst a
  intro col
  apply Classical.byContradiction
  intro hno
  rado_refute hno using (include_str "Certificates/abb_11_6.json")

/-- Exact value on every admissible coefficient of the b=6 slice. -/
theorem exact_abb_b_six {a : Nat} (ha : 11≤a) (hc : Nat.gcd a 6=1) :
    IsRadoNumber3 a 6 6 (a^3+a^2+13*a+1) := by
  have hle := Nat.mul_le_mul_right a ha
  refine ⟨conjecture_1_1_lower a 6 hc (by decide) (by omega) (by omega),?_⟩
  have hg : Nat.gcd (a%6) 6=1 := by rwa [← Nat.gcd_rec,Nat.gcd_comm]
  have h0 : a%6≠0 := by intro h; rw [h] at hg; contradiction
  have h2 : a%6≠2 := by intro h; rw [h] at hg; contradiction
  have h3 : a%6≠3 := by intro h; rw [h] at hg; contradiction
  have h4 : a%6≠4 := by intro h; rw [h] at hg; contradiction
  have residues : a%6=1 ∨ a%6=5 := by omega
  rcases residues with h | h
  · by_cases enough : 13≤a
    · have eqn : 6*((a-13)/6)+13=a := by omega
      exact eqn ▸ Symbolic.upper_of_forces Symbolic.six_one_core ((a-13)/6)
    · omega
  · by_cases enough : 17≤a
    · have eqn : 6*((a-17)/6)+17=a := by omega
      exact eqn ▸ Symbolic.upper_of_forces Symbolic.six_five_core ((a-17)/6)
    · exact small_upper (by omega)

end RadoNumbers
