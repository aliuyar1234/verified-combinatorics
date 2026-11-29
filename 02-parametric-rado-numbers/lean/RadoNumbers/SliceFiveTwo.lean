import RadoNumbers.SymbolicCertificate

namespace RadoNumbers.Symbolic

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem five_two_core : Forces 5 12 5 := by
  symbolic_abb "Certificates/abb_symbolic_5_5_12.json"

end RadoNumbers.Symbolic
