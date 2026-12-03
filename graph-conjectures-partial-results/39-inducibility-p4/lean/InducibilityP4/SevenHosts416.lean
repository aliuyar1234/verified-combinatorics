import InducibilityP4.SevenHosts

namespace InducibilityP4.Seven.Hosts

set_option maxRecDepth 500000

set_option maxHeartbeats 0

theorem check416 : value (Canon.graph 7 40444) ≤ ub := by decide +kernel

theorem check417 : value (Canon.graph 7 40670) ≤ ub := by decide +kernel

theorem check418 : value (Canon.graph 7 40684) ≤ ub := by decide +kernel

theorem check419 : value (Canon.graph 7 40692) ≤ ub := by decide +kernel

theorem check420 : value (Canon.graph 7 40694) ≤ ub := by decide +kernel

theorem check421 : value (Canon.graph 7 40880) ≤ ub := by decide +kernel

theorem check422 : value (Canon.graph 7 40881) ≤ ub := by decide +kernel

theorem check423 : value (Canon.graph 7 40883) ≤ ub := by decide +kernel

end InducibilityP4.Seven.Hosts
