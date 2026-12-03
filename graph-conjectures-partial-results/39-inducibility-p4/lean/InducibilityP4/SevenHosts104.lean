import InducibilityP4.SevenHosts

namespace InducibilityP4.Seven.Hosts

set_option maxRecDepth 500000

set_option maxHeartbeats 0

theorem check104 : value (Canon.graph 7 3440) ≤ ub := by decide +kernel

theorem check105 : value (Canon.graph 7 3441) ≤ ub := by decide +kernel

theorem check106 : value (Canon.graph 7 3443) ≤ ub := by decide +kernel

theorem check107 : value (Canon.graph 7 3447) ≤ ub := by decide +kernel

theorem check108 : value (Canon.graph 7 3448) ≤ ub := by decide +kernel

theorem check109 : value (Canon.graph 7 3449) ≤ ub := by decide +kernel

theorem check110 : value (Canon.graph 7 3451) ≤ ub := by decide +kernel

theorem check111 : value (Canon.graph 7 3452) ≤ ub := by decide +kernel

end InducibilityP4.Seven.Hosts
