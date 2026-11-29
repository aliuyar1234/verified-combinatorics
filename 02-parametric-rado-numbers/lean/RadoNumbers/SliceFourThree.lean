import RadoNumbers.SymbolicCertificate

namespace RadoNumbers.Symbolic

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem four_three_core : Forces 4 11 4 := by
  symbolic_abb "Certificates/abb_symbolic_4_4_11.json"

end RadoNumbers.Symbolic
