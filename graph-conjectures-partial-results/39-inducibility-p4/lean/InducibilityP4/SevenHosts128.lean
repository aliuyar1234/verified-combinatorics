import InducibilityP4.SevenHosts

namespace InducibilityP4.Seven.Hosts

set_option maxRecDepth 500000

set_option maxHeartbeats 0

theorem check128 : value (Canon.graph 7 3949) ≤ ub := by decide +kernel

theorem check129 : value (Canon.graph 7 3950) ≤ ub := by decide +kernel

theorem check130 : value (Canon.graph 7 3951) ≤ ub := by decide +kernel

theorem check131 : value (Canon.graph 7 3958) ≤ ub := by decide +kernel

theorem check132 : value (Canon.graph 7 3959) ≤ ub := by decide +kernel

theorem check133 : value (Canon.graph 7 3966) ≤ ub := by decide +kernel

theorem check134 : value (Canon.graph 7 3967) ≤ ub := by decide +kernel

theorem check135 : value (Canon.graph 7 4094) ≤ ub := by decide +kernel

end InducibilityP4.Seven.Hosts
