import InducibilityP4.SevenHosts

namespace InducibilityP4.Seven.Hosts

set_option maxRecDepth 500000

set_option maxHeartbeats 0

theorem check120 : value (Canon.graph 7 3873) ≤ ub := by decide +kernel

theorem check121 : value (Canon.graph 7 3875) ≤ ub := by decide +kernel

theorem check122 : value (Canon.graph 7 3879) ≤ ub := by decide +kernel

theorem check123 : value (Canon.graph 7 3885) ≤ ub := by decide +kernel

theorem check124 : value (Canon.graph 7 3887) ≤ ub := by decide +kernel

theorem check125 : value (Canon.graph 7 3903) ≤ ub := by decide +kernel

theorem check126 : value (Canon.graph 7 3947) ≤ ub := by decide +kernel

theorem check127 : value (Canon.graph 7 3948) ≤ ub := by decide +kernel

end InducibilityP4.Seven.Hosts
