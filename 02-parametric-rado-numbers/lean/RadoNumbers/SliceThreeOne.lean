import RadoNumbers.SymbolicCertificate

namespace RadoNumbers.Symbolic

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem three_one_core : Forces 3 4 3 := by
  symbolic_abb "Certificates/abb_symbolic_3_3_4.json"

end RadoNumbers.Symbolic
