import InducibilityP4.SevenHosts

namespace InducibilityP4.Seven.Hosts

set_option maxRecDepth 500000

set_option maxHeartbeats 0

theorem check24 : value (Canon.graph 7 223) ≤ ub := by decide +kernel

theorem check25 : value (Canon.graph 7 235) ≤ ub := by decide +kernel

theorem check26 : value (Canon.graph 7 236) ≤ ub := by decide +kernel

theorem check27 : value (Canon.graph 7 237) ≤ ub := by decide +kernel

theorem check28 : value (Canon.graph 7 239) ≤ ub := by decide +kernel

theorem check29 : value (Canon.graph 7 254) ≤ ub := by decide +kernel

theorem check30 : value (Canon.graph 7 255) ≤ ub := by decide +kernel

theorem check31 : value (Canon.graph 7 507) ≤ ub := by decide +kernel

end InducibilityP4.Seven.Hosts
