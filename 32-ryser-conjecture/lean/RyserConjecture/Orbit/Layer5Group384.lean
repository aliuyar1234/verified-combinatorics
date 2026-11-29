import RyserConjecture.Orbit.Data

namespace RyserConjecture.Replay

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem block384 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (384+j)) = true := by decide +kernel

private theorem block388 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (388+j)) = true := by decide +kernel

private theorem block392 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (392+j)) = true := by decide +kernel

private theorem block396 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (396+j)) = true := by decide +kernel

private theorem block400 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (400+j)) = true := by decide +kernel

private theorem block404 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (404+j)) = true := by decide +kernel

private theorem block408 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (408+j)) = true := by decide +kernel

private theorem block412 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (412+j)) = true := by decide +kernel

theorem checkedLayer5Group384 (j : Nat) (lo : 384 ≤ j) (hi : j < 416) : (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) j = true := by
  by_cases b384 : j < 388
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block384 (by omega) (by omega)
  by_cases b388 : j < 392
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block388 (by omega) (by omega)
  by_cases b392 : j < 396
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block392 (by omega) (by omega)
  by_cases b396 : j < 400
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block396 (by omega) (by omega)
  by_cases b400 : j < 404
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block400 (by omega) (by omega)
  by_cases b404 : j < 408
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block404 (by omega) (by omega)
  by_cases b408 : j < 412
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block408 (by omega) (by omega)
  exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block412 (by omega) (by omega)

end RyserConjecture.Replay
