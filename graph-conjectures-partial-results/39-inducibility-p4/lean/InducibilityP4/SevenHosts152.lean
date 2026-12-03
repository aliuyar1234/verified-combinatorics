import InducibilityP4.SevenHosts

namespace InducibilityP4.Seven.Hosts

set_option maxRecDepth 500000

set_option maxHeartbeats 0

theorem check152 : value (Canon.graph 7 16350) ≤ ub := by decide +kernel

theorem check153 : value (Canon.graph 7 16351) ≤ ub := by decide +kernel

theorem check154 : value (Canon.graph 7 16383) ≤ ub := by decide +kernel

theorem check155 : value (Canon.graph 7 32767) ≤ ub := by decide +kernel

theorem check156 : value (Canon.graph 7 33868) ≤ ub := by decide +kernel

theorem check157 : value (Canon.graph 7 33869) ≤ ub := by decide +kernel

theorem check158 : value (Canon.graph 7 33876) ≤ ub := by decide +kernel

theorem check159 : value (Canon.graph 7 33877) ≤ ub := by decide +kernel

end InducibilityP4.Seven.Hosts
