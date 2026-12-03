import InducibilityP4.SevenHosts

namespace InducibilityP4.Seven.Hosts

set_option maxRecDepth 500000

set_option maxHeartbeats 0

theorem check8 : value (Canon.graph 7 30) ≤ ub := by decide +kernel

theorem check9 : value (Canon.graph 7 31) ≤ ub := by decide +kernel

theorem check10 : value (Canon.graph 7 63) ≤ ub := by decide +kernel

theorem check11 : value (Canon.graph 7 75) ≤ ub := by decide +kernel

theorem check12 : value (Canon.graph 7 76) ≤ ub := by decide +kernel

theorem check13 : value (Canon.graph 7 77) ≤ ub := by decide +kernel

theorem check14 : value (Canon.graph 7 79) ≤ ub := by decide +kernel

theorem check15 : value (Canon.graph 7 86) ≤ ub := by decide +kernel

end InducibilityP4.Seven.Hosts
