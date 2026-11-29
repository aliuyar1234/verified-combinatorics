import RadoNumbers.FiniteCases
import RadoNumbers.SliceThreeOne
import RadoNumbers.SliceThreeTwo

namespace RadoNumbers

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem exact_eight : IsRadoNumber3 8 3 3 633 := by
  refine ⟨conjecture_1_1_lower 8 3 (by decide) (by decide) (by decide) (by decide), ?_⟩
  intro col
  apply Classical.byContradiction
  intro h
  rado_refute h using (include_str "Certificates/abb_8_3.json")

/-- Conjecture 1.1 on the complete b=3 slice. -/
theorem exact_abb_b_three {a : Nat} (ha : 4 ≤ a) (hc : Nat.gcd a 3 = 1) :
    IsRadoNumber3 a 3 3 (a^3+a^2+7*a+1) := by
  have hle := Nat.mul_le_mul_right a ha
  refine ⟨conjecture_1_1_lower a 3 hc (by decide) (by omega) (by omega), ?_⟩
  have hrem : a % 3 ≠ 0 := by
    intro he
    have hg : Nat.gcd 3 a = 3 := by rw [Nat.gcd_rec, he]; simp
    rw [Nat.gcd_comm] at hc
    omega
  by_cases h1 : a % 3 = 1
  · have hs : 3*((a-4)/3)+4 = a := by omega
    exact hs ▸ Symbolic.upper_of_forces Symbolic.three_one_core ((a-4)/3)
  by_cases h11 : 11 ≤ a
  · have hs : 3*((a-11)/3)+11 = a := by omega
    exact hs ▸ Symbolic.upper_of_forces Symbolic.three_two_core ((a-11)/3)
  have h : a=5 ∨ a=8 := by omega
  rcases h with rfl | rfl
  · exact exact_abb_5_3.2
  · exact exact_eight.2

end RadoNumbers
