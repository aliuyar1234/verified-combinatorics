import InducibilityP4.SevenHosts

namespace InducibilityP4.Seven.Hosts

set_option maxRecDepth 500000

set_option maxHeartbeats 0

theorem check256 : value (Canon.graph 7 35321) ≤ ub := by decide +kernel

theorem check257 : value (Canon.graph 7 35322) ≤ ub := by decide +kernel

theorem check258 : value (Canon.graph 7 35323) ≤ ub := by decide +kernel

theorem check259 : value (Canon.graph 7 35326) ≤ ub := by decide +kernel

theorem check260 : value (Canon.graph 7 35616) ≤ ub := by decide +kernel

theorem check261 : value (Canon.graph 7 35617) ≤ ub := by decide +kernel

theorem check262 : value (Canon.graph 7 35618) ≤ ub := by decide +kernel

theorem check263 : value (Canon.graph 7 35619) ≤ ub := by decide +kernel

end InducibilityP4.Seven.Hosts
