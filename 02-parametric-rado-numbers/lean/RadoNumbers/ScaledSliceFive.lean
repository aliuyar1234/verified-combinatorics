import RadoNumbers.HomogeneousUpper
import RadoNumbers.SliceFiveOne
import RadoNumbers.SliceFiveTwo
import RadoNumbers.SliceFiveThree
import RadoNumbers.SliceFiveFour

namespace RadoNumbers

/-- When the second coefficient is 5k, integral homogenization of the four
residue certificates gives the bound when a and k are units modulo five. -/
theorem abb_scaled_five_upper {a k : Nat} (hk : 1≤k) (ha : 14*k≤a)
    (hka : k%5≠0) (haa : a%5≠0) :
    RadoUpperBound3 a (5*k) (5*k) (a^3+k*a^2+11*k^2*a+k^3) := by
  have use {r : Nat} (h : Symbolic.Forces 5 r 5) (he : 5*((a-r*k)/5)+r*k=a) := by
    have hu := abb_upper_of_homogenized_forces h ((a-r*k)/5) k hk
    dsimp only at hu
    rw [he] at hu
    exact hu
  have cases : 5*((a-11*k)/5)+11*k=a ∨ 5*((a-12*k)/5)+12*k=a ∨
      5*((a-13*k)/5)+13*k=a ∨ 5*((a-14*k)/5)+14*k=a := by
    have ak : a=5*(a/5)+a%5 := by omega
    have kk : k=5*(k/5)+k%5 := by omega
    have ac : a%5=1 ∨ a%5=2 ∨ a%5=3 ∨ a%5=4 := by omega
    have kc : k%5=1 ∨ k%5=2 ∨ k%5=3 ∨ k%5=4 := by omega
    rcases ac with ac | ac | ac | ac <;> rcases kc with kc | kc | kc | kc <;>
      rw [ac] at ak <;> rw [kc] at kk <;> omega
  rcases cases with h | h | h | h
  · exact use Symbolic.five_one_core h
  · exact use Symbolic.five_two_core h
  · exact use Symbolic.five_three_core h
  · exact use Symbolic.five_four_core h

end RadoNumbers
