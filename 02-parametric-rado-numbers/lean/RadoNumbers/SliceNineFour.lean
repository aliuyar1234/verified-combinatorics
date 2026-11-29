import RadoNumbers.SymbolicCertificate

namespace RadoNumbers.Symbolic

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem nine_four_core : Forces 9 22 9 := by
  symbolic_abb "Certificates/abb_symbolic_9_9_22.json"

end RadoNumbers.Symbolic
