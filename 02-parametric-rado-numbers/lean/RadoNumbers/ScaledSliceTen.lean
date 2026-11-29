import RadoNumbers.HomogeneousUpper
import RadoNumbers.SliceTenOne
import RadoNumbers.SliceTenThree
import RadoNumbers.SliceTenSeven
import RadoNumbers.SliceTenNine

namespace RadoNumbers

/-- When the second coefficient is 10k, integral homogenization of the four
residue certificates gives the bound when a and k are units modulo ten. -/
theorem abb_scaled_ten_upper {a k : Nat} (hk : 1≤k) (ha : 29*k≤a)
    (hko : k%2=1) (hka : k%5≠0) (hao : a%2=1) (haa : a%5≠0) :
    RadoUpperBound3 a (10*k) (10*k) (a^3+k*a^2+21*k^2*a+k^3) := by
  have use {r : Nat} (h : Symbolic.Forces 10 r 10) (he : 10*((a-r*k)/10)+r*k=a) := by
    have hu := abb_upper_of_homogenized_forces h ((a-r*k)/10) k hk
    dsimp only at hu
    rw [he] at hu
    exact hu
  have cases : 10*((a-21*k)/10)+21*k=a ∨ 10*((a-23*k)/10)+23*k=a ∨
      10*((a-27*k)/10)+27*k=a ∨ 10*((a-29*k)/10)+29*k=a := by
    have ak : a=10*(a/10)+a%10 := by omega
    have kk : k=10*(k/10)+k%10 := by omega
    have ac : a%10=1 ∨ a%10=3 ∨ a%10=7 ∨ a%10=9 := by omega
    have kc : k%10=1 ∨ k%10=3 ∨ k%10=7 ∨ k%10=9 := by omega
    rcases ac with ac | ac | ac | ac <;> rcases kc with kc | kc | kc | kc <;>
      rw [ac] at ak <;> rw [kc] at kk <;> omega
  rcases cases with h | h | h | h
  · exact use Symbolic.ten_one_core h
  · exact use Symbolic.ten_three_core h
  · exact use Symbolic.ten_seven_core h
  · exact use Symbolic.ten_nine_core h

end RadoNumbers
