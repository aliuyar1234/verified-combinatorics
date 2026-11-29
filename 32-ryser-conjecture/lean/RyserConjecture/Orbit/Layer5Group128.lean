import RyserConjecture.Orbit.Data

namespace RyserConjecture.Replay

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem block128 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (128+j)) = true := by decide +kernel

private theorem block132 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (132+j)) = true := by decide +kernel

private theorem block136 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (136+j)) = true := by decide +kernel

private theorem block140 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (140+j)) = true := by decide +kernel

private theorem block144 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (144+j)) = true := by decide +kernel

private theorem block148 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (148+j)) = true := by decide +kernel

private theorem block152 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (152+j)) = true := by decide +kernel

private theorem block156 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (156+j)) = true := by decide +kernel

theorem checkedLayer5Group128 (j : Nat) (lo : 128 ≤ j) (hi : j < 160) : (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) j = true := by
  by_cases b128 : j < 132
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block128 (by omega) (by omega)
  by_cases b132 : j < 136
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block132 (by omega) (by omega)
  by_cases b136 : j < 140
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block136 (by omega) (by omega)
  by_cases b140 : j < 144
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block140 (by omega) (by omega)
  by_cases b144 : j < 148
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block144 (by omega) (by omega)
  by_cases b148 : j < 152
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block148 (by omega) (by omega)
  by_cases b152 : j < 156
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block152 (by omega) (by omega)
  exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block156 (by omega) (by omega)

end RyserConjecture.Replay
