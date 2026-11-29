import RadoNumbers.Conj11Lower
import RadoNumbers.SliceFiveOne
import RadoNumbers.SliceFiveTwo
import RadoNumbers.SliceFiveThree
import RadoNumbers.SliceFiveFour
import RadoNumbers.SliceFiveSmall

namespace RadoNumbers

/-- Conjecture 1.1 on the complete b=5 slice. -/
theorem exact_abb_b_five {a : Nat} (ha : 7 ≤ a) (hc : Nat.gcd a 5 = 1) :
    IsRadoNumber3 a 5 5 (a^3+a^2+11*a+1) := by
  have hle := Nat.mul_le_mul_right a ha
  refine ⟨conjecture_1_1_lower a 5 hc (by decide) (by omega) (by omega), ?_⟩
  have h0 : a % 5 ≠ 0 := by
    intro he
    have hg : Nat.gcd 5 a = 5 := by rw [Nat.gcd_rec, he]; simp
    rw [Nat.gcd_comm] at hc
    omega
  by_cases small : a≤9
  · exact abb_b_five_small_upper (by omega)
  have h : a%5=1 ∨ a%5=2 ∨ a%5=3 ∨ a%5=4 := by omega
  rcases h with h | h | h | h
  · have hs : 5*((a-11)/5)+11 = a := by omega
    exact hs ▸ Symbolic.upper_of_forces Symbolic.five_one_core ((a-11)/5)
  · have hs : 5*((a-12)/5)+12 = a := by omega
    exact hs ▸ Symbolic.upper_of_forces Symbolic.five_two_core ((a-12)/5)
  · have hs : 5*((a-13)/5)+13 = a := by omega
    exact hs ▸ Symbolic.upper_of_forces Symbolic.five_three_core ((a-13)/5)
  · have hs : 5*((a-14)/5)+14 = a := by omega
    exact hs ▸ Symbolic.upper_of_forces Symbolic.five_four_core ((a-14)/5)

end RadoNumbers
