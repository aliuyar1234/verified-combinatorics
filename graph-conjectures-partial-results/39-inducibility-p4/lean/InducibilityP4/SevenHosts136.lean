import InducibilityP4.SevenHosts

namespace InducibilityP4.Seven.Hosts

set_option maxRecDepth 500000

set_option maxHeartbeats 0

theorem check136 : value (Canon.graph 7 4095) ≤ ub := by decide +kernel

theorem check137 : value (Canon.graph 7 7672) ≤ ub := by decide +kernel

theorem check138 : value (Canon.graph 7 7673) ≤ ub := by decide +kernel

theorem check139 : value (Canon.graph 7 7675) ≤ ub := by decide +kernel

theorem check140 : value (Canon.graph 7 7679) ≤ ub := by decide +kernel

theorem check141 : value (Canon.graph 7 7902) ≤ ub := by decide +kernel

theorem check142 : value (Canon.graph 7 7903) ≤ ub := by decide +kernel

theorem check143 : value (Canon.graph 7 7915) ≤ ub := by decide +kernel

end InducibilityP4.Seven.Hosts
