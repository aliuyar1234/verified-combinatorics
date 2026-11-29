import RadoNumbers.SymbolicCertificate

namespace RadoNumbers.Symbolic

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem ten_three_core : Forces 10 23 10 := by
  symbolic_abb "Certificates/abb_symbolic_10_10_23.json"

end RadoNumbers.Symbolic
