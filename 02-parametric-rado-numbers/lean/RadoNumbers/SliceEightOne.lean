import RadoNumbers.SymbolicCertificate

namespace RadoNumbers.Symbolic

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem eight_one_core : Forces 8 17 8 := by
  symbolic_abb "Certificates/abb_symbolic_8_8_17.json"

end RadoNumbers.Symbolic
