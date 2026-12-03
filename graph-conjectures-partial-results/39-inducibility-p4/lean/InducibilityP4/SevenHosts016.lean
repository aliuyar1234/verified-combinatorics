import InducibilityP4.SevenHosts

namespace InducibilityP4.Seven.Hosts

set_option maxRecDepth 500000

set_option maxHeartbeats 0

theorem check16 : value (Canon.graph 7 87) ≤ ub := by decide +kernel

theorem check17 : value (Canon.graph 7 94) ≤ ub := by decide +kernel

theorem check18 : value (Canon.graph 7 95) ≤ ub := by decide +kernel

theorem check19 : value (Canon.graph 7 116) ≤ ub := by decide +kernel

theorem check20 : value (Canon.graph 7 117) ≤ ub := by decide +kernel

theorem check21 : value (Canon.graph 7 119) ≤ ub := by decide +kernel

theorem check22 : value (Canon.graph 7 127) ≤ ub := by decide +kernel

theorem check23 : value (Canon.graph 7 222) ≤ ub := by decide +kernel

end InducibilityP4.Seven.Hosts
