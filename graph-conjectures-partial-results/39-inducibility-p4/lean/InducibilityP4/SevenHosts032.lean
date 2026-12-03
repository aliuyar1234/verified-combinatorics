import InducibilityP4.SevenHosts

namespace InducibilityP4.Seven.Hosts

set_option maxRecDepth 500000

set_option maxHeartbeats 0

theorem check32 : value (Canon.graph 7 511) ≤ ub := by decide +kernel

theorem check33 : value (Canon.graph 7 1023) ≤ ub := by decide +kernel

theorem check34 : value (Canon.graph 7 1099) ≤ ub := by decide +kernel

theorem check35 : value (Canon.graph 7 1100) ≤ ub := by decide +kernel

theorem check36 : value (Canon.graph 7 1101) ≤ ub := by decide +kernel

theorem check37 : value (Canon.graph 7 1103) ≤ ub := by decide +kernel

theorem check38 : value (Canon.graph 7 1108) ≤ ub := by decide +kernel

theorem check39 : value (Canon.graph 7 1109) ≤ ub := by decide +kernel

end InducibilityP4.Seven.Hosts
