import RadoNumbers.SymbolicCertificate

namespace RadoNumbers.Symbolic

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem six_five_core : Forces 6 17 6 := by
  symbolic_abb "Certificates/abb_symbolic_6_6_17.json"

end RadoNumbers.Symbolic
