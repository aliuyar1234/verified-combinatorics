import RyserConjecture.Orbit.Data

namespace RyserConjecture.Replay

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem block672 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (672+j)) = true := by decide +kernel

private theorem block676 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (676+j)) = true := by decide +kernel

private theorem block680 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (680+j)) = true := by decide +kernel

private theorem block684 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (684+j)) = true := by decide +kernel

private theorem block688 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (688+j)) = true := by decide +kernel

private theorem block692 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (692+j)) = true := by decide +kernel

private theorem block696 : ((List.range 1).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (696+j)) = true := by decide +kernel

theorem checkedLayer5Group672 (j : Nat) (lo : 672 ≤ j) (hi : j < 697) : (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) j = true := by
  by_cases b672 : j < 676
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block672 (by omega) (by omega)
  by_cases b676 : j < 680
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block676 (by omega) (by omega)
  by_cases b680 : j < 684
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block680 (by omega) (by omega)
  by_cases b684 : j < 688
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block684 (by omega) (by omega)
  by_cases b688 : j < 692
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block688 (by omega) (by omega)
  by_cases b692 : j < 696
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block692 (by omega) (by omega)
  exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block696 (by omega) (by omega)

end RyserConjecture.Replay
