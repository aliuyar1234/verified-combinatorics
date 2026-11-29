import RadoNumbers.Conj11Lower
import RadoNumbers.SliceFourOne
import RadoNumbers.SliceFourThree

namespace RadoNumbers

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem upper_seven_four : RadoUpperBound3 7 4 4 456 := by
  intro col
  apply Classical.byContradiction
  intro h
  rado_refute h using (include_str "Certificates/abb_7_4.json")

/-- Conjecture 1.1 on the complete b=4 slice. -/
theorem exact_abb_b_four {a : Nat} (ha : 7 ≤ a) (ho : a % 2 = 1) :
    IsRadoNumber3 a 4 4 (a^3+a^2+9*a+1) := by
  have h : a % 4 = 1 ∨ a % 4 = 3 := by omega
  have hc : Nat.gcd a 4 = 1 := by
    rw [Nat.gcd_comm, Nat.gcd_rec]
    rcases h with h | h <;> rw [h] <;> decide
  have hle := Nat.mul_le_mul_right a ha
  refine ⟨conjecture_1_1_lower a 4 hc (by decide) (by omega) (by omega), ?_⟩
  rcases h with h | h
  · have hs : 4*((a-9)/4)+9 = a := by omega
    exact hs ▸ Symbolic.upper_of_forces Symbolic.four_one_core ((a-9)/4)
  by_cases hl : 11 ≤ a
  · have hs : 4*((a-11)/4)+11 = a := by omega
    exact hs ▸ Symbolic.upper_of_forces Symbolic.four_three_core ((a-11)/4)
  have : a=7 := by omega
  subst a
  exact upper_seven_four

end RadoNumbers
