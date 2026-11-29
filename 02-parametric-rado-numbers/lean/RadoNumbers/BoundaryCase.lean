import RadoNumbers.Conj11Lower
import RadoNumbers.FiniteCertificate

namespace RadoNumbers

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
/-- The parameter inequality has slack four in this case. -/
theorem exact_abb_83_52 : IsRadoNumber3 83 52 52 587392 := by
  refine ⟨conjecture_1_1_lower 83 52 (by decide) (by decide) (by decide) (by decide), ?_⟩
  intro col
  change HasMonoSol3 83 52 52 587392 col
  apply Classical.byContradiction
  intro h
  rado_refute h using (include_str "Certificates/abb_83_52.json")

end RadoNumbers
