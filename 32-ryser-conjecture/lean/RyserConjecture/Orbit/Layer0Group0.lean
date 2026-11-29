import RyserConjecture.Orbit.Data

namespace RyserConjecture.Replay

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem block0 : ((List.range 1).all fun j => (fun j => orbitStep (orbitBoard0 j) orbitBoard1 1 (orbitMove0 j)) (0+j)) = true := by decide +kernel

theorem checkedLayer0Group0 (j : Nat) (lo : 0 ≤ j) (hi : j < 1) : (fun j => orbitStep (orbitBoard0 j) orbitBoard1 1 (orbitMove0 j)) j = true := by
  exact orbitInterval (p := (fun j => orbitStep (orbitBoard0 j) orbitBoard1 1 (orbitMove0 j))) block0 (by omega) (by omega)

end RyserConjecture.Replay
