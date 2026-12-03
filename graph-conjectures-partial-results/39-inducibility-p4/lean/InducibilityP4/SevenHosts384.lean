import InducibilityP4.SevenHosts

namespace InducibilityP4.Seven.Hosts

set_option maxRecDepth 500000

set_option maxHeartbeats 0

theorem check384 : value (Canon.graph 7 39605) ≤ ub := by decide +kernel

theorem check385 : value (Canon.graph 7 39606) ≤ ub := by decide +kernel

theorem check386 : value (Canon.graph 7 39614) ≤ ub := by decide +kernel

theorem check387 : value (Canon.graph 7 39644) ≤ ub := by decide +kernel

theorem check388 : value (Canon.graph 7 39646) ≤ ub := by decide +kernel

theorem check389 : value (Canon.graph 7 39657) ≤ ub := by decide +kernel

theorem check390 : value (Canon.graph 7 39659) ≤ ub := by decide +kernel

theorem check391 : value (Canon.graph 7 39660) ≤ ub := by decide +kernel

end InducibilityP4.Seven.Hosts
