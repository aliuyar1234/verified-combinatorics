import RadoNumbers.SymbolicCertificate

namespace RadoNumbers.Symbolic

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem seven_five_core : Forces 7 19 7 := by
  symbolic_abb "Certificates/abb_symbolic_7_7_19.json"

end RadoNumbers.Symbolic
