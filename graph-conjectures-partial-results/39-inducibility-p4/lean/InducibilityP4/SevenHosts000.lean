import InducibilityP4.SevenHosts

namespace InducibilityP4.Seven.Hosts

set_option maxRecDepth 500000

set_option maxHeartbeats 0

theorem check0 : value (Canon.graph 7 0) ≤ ub := by decide +kernel

theorem check1 : value (Canon.graph 7 1) ≤ ub := by decide +kernel

theorem check2 : value (Canon.graph 7 3) ≤ ub := by decide +kernel

theorem check3 : value (Canon.graph 7 7) ≤ ub := by decide +kernel

theorem check4 : value (Canon.graph 7 11) ≤ ub := by decide +kernel

theorem check5 : value (Canon.graph 7 12) ≤ ub := by decide +kernel

theorem check6 : value (Canon.graph 7 13) ≤ ub := by decide +kernel

theorem check7 : value (Canon.graph 7 15) ≤ ub := by decide +kernel

end InducibilityP4.Seven.Hosts
