import RyserConjecture.Orbit.Data

namespace RyserConjecture.Replay

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem block0 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard2 j) orbitBoard3 16 (orbitMove2 j)) (0+j)) = true := by decide +kernel

theorem checkedLayer2Group0 (j : Nat) (lo : 0 ≤ j) (hi : j < 4) : (fun j => orbitStep (orbitBoard2 j) orbitBoard3 16 (orbitMove2 j)) j = true := by
  exact orbitInterval (p := (fun j => orbitStep (orbitBoard2 j) orbitBoard3 16 (orbitMove2 j))) block0 (by omega) (by omega)

end RyserConjecture.Replay
