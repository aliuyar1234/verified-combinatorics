import RadoNumbers.IntegerPolynomialObstruction
import RadoNumbers.ArrayCertificate
import RadoNumbers.FiniteCases
import RadoNumbers.SymbolicObstruction
import RadoNumbers.Conj12UpperReduction
import RadoNumbers.BoundaryCase
import RadoNumbers.BoundarySlackOne
import RadoNumbers.SliceTwo
import RadoNumbers.SliceThree
import RadoNumbers.SliceFour
import RadoNumbers.SliceFive
import RadoNumbers.HomogeneousUpper
import RadoNumbers.ProductObstruction
import RadoNumbers.HomogeneousObstruction
import RadoNumbers.FivePointReduction
import RadoNumbers.ScaledSliceFive
import RadoNumbers.SliceSix
import RadoNumbers.SliceSeven
import RadoNumbers.SliceEight
import RadoNumbers.SliceNine
import RadoNumbers.SliceTen
import RadoNumbers.ScaledSliceTen

namespace RadoNumbers

/-- Every admissible pair in the first conjecture with a at most five. -/
theorem conjecture_1_1_through_five {a b : Nat} (ha : a ≤ 5) (hb : 3 ≤ b)
    (hba : b < a) (hineq : b*b+b*a < a*a+a+b) :
    IsRadoNumber3 a b b (a^3+a^2+(2*b+1)*a+1) := by
  have h : (a=4 ∧ b=3) ∨ (a=5 ∧ b=3) ∨ (a=5 ∧ b=4) := by omega
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact exact_abb_4_3
  · exact exact_abb_5_3
  · contradiction

/-- Every admissible pair in the second conjecture with a at most five. -/
theorem conjecture_1_2_through_five {a b : Nat} (ha : a ≤ 5) (hodd : a%2=1)
    (ha3 : 3 ≤ a) (hab : a < b) (hba : b ≤ 2*a-1) :
    IsRadoNumber3 a a b (a^3*b) := by
  have h : a=3 ∨ a=5 := by omega
  rcases h with rfl | rfl
  · have h : b=4 ∨ b=5 := by omega
    rcases h with rfl | rfl
    · exact exact_aab_3_4
    · exact exact_aab_3_5
  · have h : b=6 ∨ b=7 ∨ b=8 ∨ b=9 := by omega
    rcases h with rfl | rfl | rfl | rfl
    · exact exact_aab_5_6
    · exact exact_aab_5_7
    · exact exact_aab_5_8
    · exact exact_aab_5_9

/-- The original first conjecture with the second coefficient at most five. -/
theorem conjecture_1_1_b_through_five {a b : Nat} (hc : Nat.gcd a b = 1)
    (hb : 3 ≤ b) (hsmall : b ≤ 5) (ha : b < a) (hw : b*b+b*a < a*a+a+b) :
    IsRadoNumber3 a b b (a^3+a^2+(2*b+1)*a+1) := by
  have h : b=3 ∨ b=4 ∨ b=5 := by omega
  rcases h with rfl | rfl | rfl
  · exact exact_abb_b_three (by omega) hc
  · have hg : Nat.gcd (a%4) 4 = 1 := by rwa [← Nat.gcd_rec, Nat.gcd_comm]
    have odd : a%2=1 := by
      apply Classical.byContradiction
      intro hn
      have hm : a%4=0 ∨ a%4=2 := by omega
      rcases hm with hm | hm <;> rw [hm] at hg <;> contradiction
    have lo : 7 ≤ a := by
      apply Classical.byContradiction
      intro hn
      have : a=5 := by omega
      subst a
      contradiction
    exact exact_abb_b_four lo odd
  · have lo : 7 ≤ a := by
      apply Classical.byContradiction
      intro hn
      have : a=6 := by omega
      subst a
      contradiction
    exact exact_abb_b_five lo hc


/-- Conjecture 1.1 for every admissible pair with second coefficient at most 8. -/
theorem conjecture_1_1_b_through_eight {a b : Nat} (hc : Nat.gcd a b=1)
    (hb : 3≤b) (hsmall : b≤8) (ha : b<a) (hw : b*b+b*a<a*a+a+b) :
    IsRadoNumber3 a b b (a^3+a^2+(2*b+1)*a+1) := by
  by_cases prev : b≤5
  · exact conjecture_1_1_b_through_five hc hb prev ha hw
  have cases : b=6 ∨ b=7 ∨ b=8 := by omega
  rcases cases with rfl | rfl | rfl
  · apply exact_abb_b_six _ hc
    apply Classical.byContradiction
    intro h
    have small : a=7 ∨ a=8 ∨ a=9 ∨ a=10 := by omega
    rcases small with rfl | rfl | rfl | rfl <;> contradiction
  · apply exact_abb_b_seven _ hc
    apply Classical.byContradiction
    intro h
    have small : a=8 ∨ a=9 ∨ a=10 := by omega
    rcases small with rfl | rfl | rfl <;> contradiction
  · apply exact_abb_b_eight _ hc
    apply Classical.byContradiction
    intro h
    have small : a=9 ∨ a=10 ∨ a=11 ∨ a=12 := by omega
    rcases small with rfl | rfl | rfl | rfl <;> contradiction

/-- The complete published parameter region with second coefficient at most ten. -/
theorem conjecture_1_1_b_through_ten {a b : Nat} (hc : Nat.gcd a b=1)
    (hb : 3≤b) (hsmall : b≤10) (ha : b<a) (hw : b*b+b*a<a*a+a+b) :
    IsRadoNumber3 a b b (a^3+a^2+(2*b+1)*a+1) := by
  by_cases prev : b≤8
  · exact conjecture_1_1_b_through_eight hc hb prev ha hw
  have cases : b=9 ∨ b=10 := by omega
  rcases cases with rfl | rfl
  · apply exact_abb_b_nine _ hc
    apply Classical.byContradiction
    intro h
    have small : a=10 ∨ a=11 ∨ a=12 ∨ a=13 := by omega
    rcases small with rfl | rfl | rfl | rfl <;> contradiction
  · apply exact_abb_b_ten _ hc
    apply Classical.byContradiction
    intro h
    have small : a=11 ∨ a=12 ∨ a=13 ∨ a=14 ∨ a=15 ∨ a=16 := by omega
    rcases small with rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction

end RadoNumbers
