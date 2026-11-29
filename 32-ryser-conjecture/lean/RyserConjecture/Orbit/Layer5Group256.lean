import RyserConjecture.Orbit.Data

namespace RyserConjecture.Replay

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem block256 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (256+j)) = true := by decide +kernel

private theorem block260 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (260+j)) = true := by decide +kernel

private theorem block264 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (264+j)) = true := by decide +kernel

private theorem block268 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (268+j)) = true := by decide +kernel

private theorem block272 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (272+j)) = true := by decide +kernel

private theorem block276 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (276+j)) = true := by decide +kernel

private theorem block280 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (280+j)) = true := by decide +kernel

private theorem block284 : ((List.range 4).all fun j => (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) (284+j)) = true := by decide +kernel

theorem checkedLayer5Group256 (j : Nat) (lo : 256 ≤ j) (hi : j < 288) : (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j)) j = true := by
  by_cases b256 : j < 260
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block256 (by omega) (by omega)
  by_cases b260 : j < 264
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block260 (by omega) (by omega)
  by_cases b264 : j < 268
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block264 (by omega) (by omega)
  by_cases b268 : j < 272
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block268 (by omega) (by omega)
  by_cases b272 : j < 276
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block272 (by omega) (by omega)
  by_cases b276 : j < 280
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block276 (by omega) (by omega)
  by_cases b280 : j < 284
  · exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block280 (by omega) (by omega)
  exact orbitInterval (p := (fun j => orbitStep (orbitBoard5 j) orbitBoard6 5919 (orbitMove5 j))) block284 (by omega) (by omega)

end RyserConjecture.Replay
