import InducibilityP4.SevenHosts

namespace InducibilityP4.Seven.Hosts

set_option maxRecDepth 500000

set_option maxHeartbeats 0

theorem check512 : value (Canon.graph 7 106344) ≤ ub := by decide +kernel

theorem check513 : value (Canon.graph 7 106348) ≤ ub := by decide +kernel

theorem check514 : value (Canon.graph 7 106352) ≤ ub := by decide +kernel

theorem check515 : value (Canon.graph 7 111564) ≤ ub := by decide +kernel

theorem check516 : value (Canon.graph 7 111585) ≤ ub := by decide +kernel

theorem check517 : value (Canon.graph 7 112468) ≤ ub := by decide +kernel

theorem check518 : value (Canon.graph 7 112481) ≤ ub := by decide +kernel

theorem check519 : value (Canon.graph 7 112524) ≤ ub := by decide +kernel

end InducibilityP4.Seven.Hosts
