import InducibilityP4.SevenHosts

namespace InducibilityP4.Seven.Hosts

set_option maxRecDepth 500000

set_option maxHeartbeats 0

theorem check432 : value (Canon.graph 7 48030) ≤ ub := by decide +kernel

theorem check433 : value (Canon.graph 7 48052) ≤ ub := by decide +kernel

theorem check434 : value (Canon.graph 7 48086) ≤ ub := by decide +kernel

theorem check435 : value (Canon.graph 7 48094) ≤ ub := by decide +kernel

theorem check436 : value (Canon.graph 7 48116) ≤ ub := by decide +kernel

theorem check437 : value (Canon.graph 7 49140) ≤ ub := by decide +kernel

theorem check438 : value (Canon.graph 7 64436) ≤ ub := by decide +kernel

theorem check439 : value (Canon.graph 7 101612) ≤ ub := by decide +kernel

end InducibilityP4.Seven.Hosts
