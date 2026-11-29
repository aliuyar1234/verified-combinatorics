import RyserConjecture.Terminal4.Data

namespace RyserConjecture.Replay

set_option maxRecDepth 100000

set_option maxHeartbeats 0

private theorem block3072 : ((List.range 32).all fun j => terminalCheck4 (3072+j)) = true := by decide +kernel

private theorem block3104 : ((List.range 32).all fun j => terminalCheck4 (3104+j)) = true := by decide +kernel

private theorem block3136 : ((List.range 32).all fun j => terminalCheck4 (3136+j)) = true := by decide +kernel

private theorem block3168 : ((List.range 32).all fun j => terminalCheck4 (3168+j)) = true := by decide +kernel

private theorem block3200 : ((List.range 32).all fun j => terminalCheck4 (3200+j)) = true := by decide +kernel

private theorem block3232 : ((List.range 32).all fun j => terminalCheck4 (3232+j)) = true := by decide +kernel

private theorem block3264 : ((List.range 32).all fun j => terminalCheck4 (3264+j)) = true := by decide +kernel

private theorem block3296 : ((List.range 32).all fun j => terminalCheck4 (3296+j)) = true := by decide +kernel

private theorem block3328 : ((List.range 32).all fun j => terminalCheck4 (3328+j)) = true := by decide +kernel

private theorem block3360 : ((List.range 32).all fun j => terminalCheck4 (3360+j)) = true := by decide +kernel

private theorem block3392 : ((List.range 32).all fun j => terminalCheck4 (3392+j)) = true := by decide +kernel

private theorem block3424 : ((List.range 32).all fun j => terminalCheck4 (3424+j)) = true := by decide +kernel

private theorem block3456 : ((List.range 32).all fun j => terminalCheck4 (3456+j)) = true := by decide +kernel

private theorem block3488 : ((List.range 32).all fun j => terminalCheck4 (3488+j)) = true := by decide +kernel

private theorem block3520 : ((List.range 32).all fun j => terminalCheck4 (3520+j)) = true := by decide +kernel

private theorem block3552 : ((List.range 32).all fun j => terminalCheck4 (3552+j)) = true := by decide +kernel

theorem term4Group3072 (i : Nat) (lo : 3072 ≤ i) (hi : i < 3584) : terminalCheck4 i = true := by
  by_cases h3072 : i < 3104
  · exact orbitInterval block3072 (by omega) (by omega)
  by_cases h3104 : i < 3136
  · exact orbitInterval block3104 (by omega) (by omega)
  by_cases h3136 : i < 3168
  · exact orbitInterval block3136 (by omega) (by omega)
  by_cases h3168 : i < 3200
  · exact orbitInterval block3168 (by omega) (by omega)
  by_cases h3200 : i < 3232
  · exact orbitInterval block3200 (by omega) (by omega)
  by_cases h3232 : i < 3264
  · exact orbitInterval block3232 (by omega) (by omega)
  by_cases h3264 : i < 3296
  · exact orbitInterval block3264 (by omega) (by omega)
  by_cases h3296 : i < 3328
  · exact orbitInterval block3296 (by omega) (by omega)
  by_cases h3328 : i < 3360
  · exact orbitInterval block3328 (by omega) (by omega)
  by_cases h3360 : i < 3392
  · exact orbitInterval block3360 (by omega) (by omega)
  by_cases h3392 : i < 3424
  · exact orbitInterval block3392 (by omega) (by omega)
  by_cases h3424 : i < 3456
  · exact orbitInterval block3424 (by omega) (by omega)
  by_cases h3456 : i < 3488
  · exact orbitInterval block3456 (by omega) (by omega)
  by_cases h3488 : i < 3520
  · exact orbitInterval block3488 (by omega) (by omega)
  by_cases h3520 : i < 3552
  · exact orbitInterval block3520 (by omega) (by omega)
  exact orbitInterval block3552 (by omega) (by omega)

end RyserConjecture.Replay
