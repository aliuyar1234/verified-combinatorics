import RyserConjecture.Orbit.Data

namespace RyserConjecture.Replay

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem block0 : ((List.range 1).all fun j => (fun j => orbitStep (orbitBoard1 j) orbitBoard2 4 (orbitMove1 j)) (0+j)) = true := by decide +kernel

theorem checkedLayer1Group0 (j : Nat) (lo : 0 ≤ j) (hi : j < 1) : (fun j => orbitStep (orbitBoard1 j) orbitBoard2 4 (orbitMove1 j)) j = true := by
  exact orbitInterval (p := (fun j => orbitStep (orbitBoard1 j) orbitBoard2 4 (orbitMove1 j))) block0 (by omega) (by omega)

end RyserConjecture.Replay
