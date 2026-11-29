import RyserConjecture.Orbit.Data

namespace RyserConjecture.Replay

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem block64 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (64+j)) = true := by decide +kernel

private theorem block68 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (68+j)) = true := by decide +kernel

private theorem block72 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (72+j)) = true := by decide +kernel

private theorem block76 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (76+j)) = true := by decide +kernel

private theorem block80 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (80+j)) = true := by decide +kernel

private theorem block84 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (84+j)) = true := by decide +kernel

private theorem block88 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (88+j)) = true := by decide +kernel

private theorem block92 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (92+j)) = true := by decide +kernel

theorem checkedLayer5Group64 (j : Nat) (lo : 64 ≤ j) (hi : j < 96) : (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) j = true := by
  by_cases b64 : j < 68
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block64 (by omega) (by omega)
  by_cases b68 : j < 72
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block68 (by omega) (by omega)
  by_cases b72 : j < 76
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block72 (by omega) (by omega)
  by_cases b76 : j < 80
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block76 (by omega) (by omega)
  by_cases b80 : j < 84
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block80 (by omega) (by omega)
  by_cases b84 : j < 88
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block84 (by omega) (by omega)
  by_cases b88 : j < 92
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block88 (by omega) (by omega)
  exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block92 (by omega) (by omega)

end RyserConjecture.Replay
