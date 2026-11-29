import RadoNumbers.SymbolicCertificate

namespace RadoNumbers.Symbolic

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem ten_nine_core : Forces 10 29 10 := by
  symbolic_abb "Certificates/abb_symbolic_10_10_29.json"

end RadoNumbers.Symbolic
