import RyserConjecture.OrbitDistinct.Data

namespace RyserConjecture.Replay.OrbitInvariant

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem verify5888 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5888+t)) = true := by decide +kernel

private theorem verify5904 : ((List.range 15).all fun t => (fun j => identify (orbitBoard6 j) == j) (5904+t)) = true := by decide +kernel

theorem ids5888 (j : Nat) (lo : 5888 ≤ j) (hi : j < 5919) : identify (orbitBoard6 j) = j := by
  apply beq_iff_eq.mp
  by_cases h5888 : j < 5904
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5888 (by omega) (by omega)
  exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5904 (by omega) (by omega)

end RyserConjecture.Replay.OrbitInvariant
