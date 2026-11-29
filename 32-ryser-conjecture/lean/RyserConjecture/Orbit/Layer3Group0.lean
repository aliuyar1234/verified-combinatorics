import RyserConjecture.Orbit.Data

namespace RyserConjecture.Replay

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem block0 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard3 j) orbitBoard4 106 (orbitMove3 j)) (0+j)) = true := by decide +kernel

private theorem block4 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard3 j) orbitBoard4 106 (orbitMove3 j)) (4+j)) = true := by decide +kernel

private theorem block8 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard3 j) orbitBoard4 106 (orbitMove3 j)) (8+j)) = true := by decide +kernel

private theorem block12 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard3 j) orbitBoard4 106 (orbitMove3 j)) (12+j)) = true := by decide +kernel

theorem checkedLayer3Group0 (j : Nat) (lo : 0 ≤ j) (hi : j < 16) : (fun j => orbitStep (orbitBoard3 j) orbitBoard4 106 (orbitMove3 j)) j = true := by
  by_cases b0 : j < 4
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard3 j) orbitBoard4 106 (orbitMove3 j))) block0 (by omega) (by omega)
  by_cases b4 : j < 8
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard3 j) orbitBoard4 106 (orbitMove3 j))) block4 (by omega) (by omega)
  by_cases b8 : j < 12
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard3 j) orbitBoard4 106 (orbitMove3 j))) block8 (by omega) (by omega)
  exact orbitInterval (p := (fun j => orbitStep (orbitBoard3 j) orbitBoard4 106 (orbitMove3 j))) block12 (by omega) (by omega)

end RyserConjecture.Replay
