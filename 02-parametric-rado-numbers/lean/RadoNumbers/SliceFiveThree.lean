import RadoNumbers.SymbolicCertificate

namespace RadoNumbers.Symbolic

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem five_three_core : Forces 5 13 5 := by
  symbolic_abb "Certificates/abb_symbolic_5_5_13.json"

end RadoNumbers.Symbolic
