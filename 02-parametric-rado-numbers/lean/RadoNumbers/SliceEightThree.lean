import RadoNumbers.SymbolicCertificate

namespace RadoNumbers.Symbolic

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem eight_three_core : Forces 8 19 8 := by
  symbolic_abb "Certificates/abb_symbolic_8_8_19.json"

end RadoNumbers.Symbolic
