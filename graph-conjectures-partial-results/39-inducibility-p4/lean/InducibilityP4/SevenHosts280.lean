import InducibilityP4.SevenHosts

namespace InducibilityP4.Seven.Hosts

set_option maxRecDepth 500000

set_option maxHeartbeats 0

theorem check280 : value (Canon.graph 7 35702) ≤ ub := by decide +kernel

theorem check281 : value (Canon.graph 7 35703) ≤ ub := by decide +kernel

theorem check282 : value (Canon.graph 7 35710) ≤ ub := by decide +kernel

theorem check283 : value (Canon.graph 7 35711) ≤ ub := by decide +kernel

theorem check284 : value (Canon.graph 7 35838) ≤ ub := by decide +kernel

theorem check285 : value (Canon.graph 7 36062) ≤ ub := by decide +kernel

theorem check286 : value (Canon.graph 7 36074) ≤ ub := by decide +kernel

theorem check287 : value (Canon.graph 7 36076) ≤ ub := by decide +kernel

end InducibilityP4.Seven.Hosts
