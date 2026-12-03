import InducibilityP4.SevenHosts

namespace InducibilityP4.Seven.Hosts

set_option maxRecDepth 500000

set_option maxHeartbeats 0

theorem check360 : value (Canon.graph 7 39356) ≤ ub := by decide +kernel

theorem check361 : value (Canon.graph 7 39416) ≤ ub := by decide +kernel

theorem check362 : value (Canon.graph 7 39417) ≤ ub := by decide +kernel

theorem check363 : value (Canon.graph 7 39419) ≤ ub := by decide +kernel

theorem check364 : value (Canon.graph 7 39420) ≤ ub := by decide +kernel

theorem check365 : value (Canon.graph 7 39572) ≤ ub := by decide +kernel

theorem check366 : value (Canon.graph 7 39573) ≤ ub := by decide +kernel

theorem check367 : value (Canon.graph 7 39574) ≤ ub := by decide +kernel

end InducibilityP4.Seven.Hosts
