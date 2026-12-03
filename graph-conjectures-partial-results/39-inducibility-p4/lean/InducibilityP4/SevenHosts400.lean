import InducibilityP4.SevenHosts

namespace InducibilityP4.Seven.Hosts

set_option maxRecDepth 500000

set_option maxHeartbeats 0

theorem check400 : value (Canon.graph 7 39673) ≤ ub := by decide +kernel

theorem check401 : value (Canon.graph 7 39674) ≤ ub := by decide +kernel

theorem check402 : value (Canon.graph 7 39676) ≤ ub := by decide +kernel

theorem check403 : value (Canon.graph 7 39678) ≤ ub := by decide +kernel

theorem check404 : value (Canon.graph 7 39856) ≤ ub := by decide +kernel

theorem check405 : value (Canon.graph 7 39857) ≤ ub := by decide +kernel

theorem check406 : value (Canon.graph 7 39859) ≤ ub := by decide +kernel

theorem check407 : value (Canon.graph 7 39860) ≤ ub := by decide +kernel

end InducibilityP4.Seven.Hosts
