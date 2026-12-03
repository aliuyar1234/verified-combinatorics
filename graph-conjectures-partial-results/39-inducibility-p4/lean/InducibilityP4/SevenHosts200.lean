import InducibilityP4.SevenHosts

namespace InducibilityP4.Seven.Hosts

set_option maxRecDepth 500000

set_option maxHeartbeats 0

theorem check200 : value (Canon.graph 7 34229) ≤ ub := by decide +kernel

theorem check201 : value (Canon.graph 7 34231) ≤ ub := by decide +kernel

theorem check202 : value (Canon.graph 7 34233) ≤ ub := by decide +kernel

theorem check203 : value (Canon.graph 7 34235) ≤ ub := by decide +kernel

theorem check204 : value (Canon.graph 7 34236) ≤ ub := by decide +kernel

theorem check205 : value (Canon.graph 7 34237) ≤ ub := by decide +kernel

theorem check206 : value (Canon.graph 7 34239) ≤ ub := by decide +kernel

theorem check207 : value (Canon.graph 7 34300) ≤ ub := by decide +kernel

end InducibilityP4.Seven.Hosts
