import InducibilityP4.SevenHosts

namespace InducibilityP4.Seven.Hosts

set_option maxRecDepth 500000

set_option maxHeartbeats 0

theorem check80 : value (Canon.graph 7 1465) ≤ ub := by decide +kernel

theorem check81 : value (Canon.graph 7 1467) ≤ ub := by decide +kernel

theorem check82 : value (Canon.graph 7 1468) ≤ ub := by decide +kernel

theorem check83 : value (Canon.graph 7 1469) ≤ ub := by decide +kernel

theorem check84 : value (Canon.graph 7 1471) ≤ ub := by decide +kernel

theorem check85 : value (Canon.graph 7 1531) ≤ ub := by decide +kernel

theorem check86 : value (Canon.graph 7 1532) ≤ ub := by decide +kernel

theorem check87 : value (Canon.graph 7 1533) ≤ ub := by decide +kernel

end InducibilityP4.Seven.Hosts
