import RyserConjecture.Orbit.Data

namespace RyserConjecture.Replay

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem block0 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j)) (0+j)) = true := by decide +kernel

private theorem block4 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j)) (4+j)) = true := by decide +kernel

private theorem block8 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j)) (8+j)) = true := by decide +kernel

private theorem block12 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j)) (12+j)) = true := by decide +kernel

private theorem block16 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j)) (16+j)) = true := by decide +kernel

private theorem block20 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j)) (20+j)) = true := by decide +kernel

private theorem block24 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j)) (24+j)) = true := by decide +kernel

private theorem block28 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j)) (28+j)) = true := by decide +kernel

private theorem block32 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j)) (32+j)) = true := by decide +kernel

private theorem block36 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j)) (36+j)) = true := by decide +kernel

private theorem block40 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j)) (40+j)) = true := by decide +kernel

private theorem block44 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j)) (44+j)) = true := by decide +kernel

private theorem block48 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j)) (48+j)) = true := by decide +kernel

private theorem block52 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j)) (52+j)) = true := by decide +kernel

private theorem block56 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j)) (56+j)) = true := by decide +kernel

private theorem block60 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j)) (60+j)) = true := by decide +kernel

theorem checkedLayer4Group0 (j : Nat) (lo : 0 ≤ j) (hi : j < 64) : (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j)) j = true := by
  by_cases b0 : j < 4
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j))) block0 (by omega) (by omega)
  by_cases b4 : j < 8
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j))) block4 (by omega) (by omega)
  by_cases b8 : j < 12
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j))) block8 (by omega) (by omega)
  by_cases b12 : j < 16
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j))) block12 (by omega) (by omega)
  by_cases b16 : j < 20
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j))) block16 (by omega) (by omega)
  by_cases b20 : j < 24
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j))) block20 (by omega) (by omega)
  by_cases b24 : j < 28
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j))) block24 (by omega) (by omega)
  by_cases b28 : j < 32
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j))) block28 (by omega) (by omega)
  by_cases b32 : j < 36
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j))) block32 (by omega) (by omega)
  by_cases b36 : j < 40
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j))) block36 (by omega) (by omega)
  by_cases b40 : j < 44
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j))) block40 (by omega) (by omega)
  by_cases b44 : j < 48
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j))) block44 (by omega) (by omega)
  by_cases b48 : j < 52
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j))) block48 (by omega) (by omega)
  by_cases b52 : j < 56
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j))) block52 (by omega) (by omega)
  by_cases b56 : j < 60
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j))) block56 (by omega) (by omega)
  exact orbitInterval (p := (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j))) block60 (by omega) (by omega)

end RyserConjecture.Replay
