import RadoNumbers.FiniteCertificate

namespace RadoNumbers

local macro "finite_upper " f:str : tactic =>
  `(tactic| (
    intro col
    apply Classical.byContradiction
    intro h
    rado_refute h using (include_str $f)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem abb_b_five_small_upper {a : Nat} (ha : a=7 ∨ a=8 ∨ a=9) :
    RadoUpperBound3 a 5 5 (a^3+a^2+11*a+1) := by
  rcases ha with rfl | rfl | rfl
  · finite_upper "Certificates/abb_7_5.json"
  · finite_upper "Certificates/abb_8_5.json"
  · finite_upper "Certificates/abb_9_5.json"

end RadoNumbers
