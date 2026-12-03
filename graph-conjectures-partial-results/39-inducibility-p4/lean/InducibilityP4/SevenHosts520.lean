import InducibilityP4.SevenHosts

namespace InducibilityP4.Seven.Hosts

set_option maxRecDepth 500000

set_option maxHeartbeats 0

theorem check520 : value (Canon.graph 7 112545) ≤ ub := by decide +kernel

theorem check521 : value (Canon.graph 7 127777) ≤ ub := by decide +kernel

end InducibilityP4.Seven.Hosts
