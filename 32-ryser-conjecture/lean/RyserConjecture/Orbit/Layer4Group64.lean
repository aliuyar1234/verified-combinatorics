import RyserConjecture.Orbit.Data

namespace RyserConjecture.Replay

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem block64 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j)) (64+j)) = true := by decide +kernel

private theorem block68 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j)) (68+j)) = true := by decide +kernel

private theorem block72 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j)) (72+j)) = true := by decide +kernel

private theorem block76 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j)) (76+j)) = true := by decide +kernel

private theorem block80 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j)) (80+j)) = true := by decide +kernel

private theorem block84 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j)) (84+j)) = true := by decide +kernel

private theorem block88 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j)) (88+j)) = true := by decide +kernel

private theorem block92 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j)) (92+j)) = true := by decide +kernel

private theorem block96 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j)) (96+j)) = true := by decide +kernel

private theorem block100 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j)) (100+j)) = true := by decide +kernel

private theorem block104 : ((List.range 2).all fun j => (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j)) (104+j)) = true := by decide +kernel

theorem checkedLayer4Group64 (j : Nat) (lo : 64 ≤ j) (hi : j < 106) : (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j)) j = true := by
  by_cases b64 : j < 68
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j))) block64 (by omega) (by omega)
  by_cases b68 : j < 72
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j))) block68 (by omega) (by omega)
  by_cases b72 : j < 76
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j))) block72 (by omega) (by omega)
  by_cases b76 : j < 80
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j))) block76 (by omega) (by omega)
  by_cases b80 : j < 84
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j))) block80 (by omega) (by omega)
  by_cases b84 : j < 88
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j))) block84 (by omega) (by omega)
  by_cases b88 : j < 92
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j))) block88 (by omega) (by omega)
  by_cases b92 : j < 96
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j))) block92 (by omega) (by omega)
  by_cases b96 : j < 100
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j))) block96 (by omega) (by omega)
  by_cases b100 : j < 104
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j))) block100 (by omega) (by omega)
  exact orbitInterval (p := (fun j => orbitStep (orbitBoard4 j) orbitBoard5 697 (orbitMove4 j))) block104 (by omega) (by omega)

end RyserConjecture.Replay
