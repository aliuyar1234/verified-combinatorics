import RadoNumbers.SymbolicCertificate

namespace RadoNumbers.Symbolic

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem seven_two_core : Forces 7 16 7 := by
  symbolic_abb "Certificates/abb_symbolic_7_7_16.json"

end RadoNumbers.Symbolic
