import RadoNumbers.SymbolicCertificate

namespace RadoNumbers.Symbolic

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem nine_one_core : Forces 9 19 9 := by
  symbolic_abb "Certificates/abb_symbolic_9_9_19.json"

end RadoNumbers.Symbolic
