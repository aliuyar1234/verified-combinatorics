import InducibilityP4.SevenHosts

namespace InducibilityP4.Seven.Hosts

set_option maxRecDepth 500000

set_option maxHeartbeats 0

theorem check160 : value (Canon.graph 7 33878) ≤ ub := by decide +kernel

theorem check161 : value (Canon.graph 7 33879) ≤ ub := by decide +kernel

theorem check162 : value (Canon.graph 7 33886) ≤ ub := by decide +kernel

theorem check163 : value (Canon.graph 7 33908) ≤ ub := by decide +kernel

theorem check164 : value (Canon.graph 7 33909) ≤ ub := by decide +kernel

theorem check165 : value (Canon.graph 7 33911) ≤ ub := by decide +kernel

theorem check166 : value (Canon.graph 7 33942) ≤ ub := by decide +kernel

theorem check167 : value (Canon.graph 7 33943) ≤ ub := by decide +kernel

end InducibilityP4.Seven.Hosts
