import InducibilityP4.SevenHosts

namespace InducibilityP4.Seven.Hosts

set_option maxRecDepth 500000

set_option maxHeartbeats 0

theorem check320 : value (Canon.graph 7 36345) ≤ ub := by decide +kernel

theorem check321 : value (Canon.graph 7 36346) ≤ ub := by decide +kernel

theorem check322 : value (Canon.graph 7 36348) ≤ ub := by decide +kernel

theorem check323 : value (Canon.graph 7 36350) ≤ ub := by decide +kernel

theorem check324 : value (Canon.graph 7 36641) ≤ ub := by decide +kernel

theorem check325 : value (Canon.graph 7 36643) ≤ ub := by decide +kernel

theorem check326 : value (Canon.graph 7 36644) ≤ ub := by decide +kernel

theorem check327 : value (Canon.graph 7 36645) ≤ ub := by decide +kernel

end InducibilityP4.Seven.Hosts
