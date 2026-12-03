import InducibilityP4.SevenHosts

namespace InducibilityP4.Seven.Hosts

set_option maxRecDepth 500000

set_option maxHeartbeats 0

theorem check40 : value (Canon.graph 7 1110) ≤ ub := by decide +kernel

theorem check41 : value (Canon.graph 7 1111) ≤ ub := by decide +kernel

theorem check42 : value (Canon.graph 7 1118) ≤ ub := by decide +kernel

theorem check43 : value (Canon.graph 7 1119) ≤ ub := by decide +kernel

theorem check44 : value (Canon.graph 7 1140) ≤ ub := by decide +kernel

theorem check45 : value (Canon.graph 7 1141) ≤ ub := by decide +kernel

theorem check46 : value (Canon.graph 7 1143) ≤ ub := by decide +kernel

theorem check47 : value (Canon.graph 7 1151) ≤ ub := by decide +kernel

end InducibilityP4.Seven.Hosts
