import RadoNumbers.Conj11Lower
import RadoNumbers.SymbolicCertificate

namespace RadoNumbers
open Symbolic

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem two_core : Forces 2 7 2 := by
  symbolic_abb "Certificates/abb_symbolic_2_2_7.json"

/-- The exact cubic on the entire odd-coefficient family with b=2. -/
theorem exact_abb_b_two {a : Nat} (ha : 7 ≤ a) (ho : a % 2 = 1) :
    IsRadoNumber3 a 2 2 (a^3+a^2+5*a+1) := by
  have h : 2*((a-7)/2)+7 = a := by omega
  exact ⟨abb_b_two_lower ha ho,h ▸ upper_of_forces two_core ((a-7)/2)⟩

end RadoNumbers
