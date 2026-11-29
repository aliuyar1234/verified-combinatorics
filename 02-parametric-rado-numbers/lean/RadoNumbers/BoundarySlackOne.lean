import RadoNumbers.Conj11Lower
import RadoNumbers.FiniteCertificate

namespace RadoNumbers

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
/-- Here the strict parameter inequality holds by exactly one. -/
theorem exact_abb_49_31 : IsRadoNumber3 49 31 31 123138 := by
  refine ⟨conjecture_1_1_lower 49 31 (by decide) (by decide) (by decide) (by decide), ?_⟩
  intro col
  apply Classical.byContradiction
  intro h
  rado_refute h using (include_str "Certificates/abb_49_31.json")

end RadoNumbers
