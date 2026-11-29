import RyserConjecture.Terminal4.Data

namespace RyserConjecture.Replay

set_option maxRecDepth 100000

set_option maxHeartbeats 0

private theorem block4096 : ((List.range 32).all fun j => terminalCheck4 (4096+j)) = true := by decide +kernel

private theorem block4128 : ((List.range 32).all fun j => terminalCheck4 (4128+j)) = true := by decide +kernel

private theorem block4160 : ((List.range 32).all fun j => terminalCheck4 (4160+j)) = true := by decide +kernel

private theorem block4192 : ((List.range 32).all fun j => terminalCheck4 (4192+j)) = true := by decide +kernel

private theorem block4224 : ((List.range 32).all fun j => terminalCheck4 (4224+j)) = true := by decide +kernel

private theorem block4256 : ((List.range 32).all fun j => terminalCheck4 (4256+j)) = true := by decide +kernel

private theorem block4288 : ((List.range 32).all fun j => terminalCheck4 (4288+j)) = true := by decide +kernel

private theorem block4320 : ((List.range 32).all fun j => terminalCheck4 (4320+j)) = true := by decide +kernel

private theorem block4352 : ((List.range 32).all fun j => terminalCheck4 (4352+j)) = true := by decide +kernel

private theorem block4384 : ((List.range 32).all fun j => terminalCheck4 (4384+j)) = true := by decide +kernel

private theorem block4416 : ((List.range 32).all fun j => terminalCheck4 (4416+j)) = true := by decide +kernel

private theorem block4448 : ((List.range 32).all fun j => terminalCheck4 (4448+j)) = true := by decide +kernel

private theorem block4480 : ((List.range 32).all fun j => terminalCheck4 (4480+j)) = true := by decide +kernel

private theorem block4512 : ((List.range 32).all fun j => terminalCheck4 (4512+j)) = true := by decide +kernel

private theorem block4544 : ((List.range 32).all fun j => terminalCheck4 (4544+j)) = true := by decide +kernel

private theorem block4576 : ((List.range 32).all fun j => terminalCheck4 (4576+j)) = true := by decide +kernel

theorem term4Group4096 (i : Nat) (lo : 4096 ≤ i) (hi : i < 4608) : terminalCheck4 i = true := by
  by_cases h4096 : i < 4128
  · exact orbitInterval block4096 (by omega) (by omega)
  by_cases h4128 : i < 4160
  · exact orbitInterval block4128 (by omega) (by omega)
  by_cases h4160 : i < 4192
  · exact orbitInterval block4160 (by omega) (by omega)
  by_cases h4192 : i < 4224
  · exact orbitInterval block4192 (by omega) (by omega)
  by_cases h4224 : i < 4256
  · exact orbitInterval block4224 (by omega) (by omega)
  by_cases h4256 : i < 4288
  · exact orbitInterval block4256 (by omega) (by omega)
  by_cases h4288 : i < 4320
  · exact orbitInterval block4288 (by omega) (by omega)
  by_cases h4320 : i < 4352
  · exact orbitInterval block4320 (by omega) (by omega)
  by_cases h4352 : i < 4384
  · exact orbitInterval block4352 (by omega) (by omega)
  by_cases h4384 : i < 4416
  · exact orbitInterval block4384 (by omega) (by omega)
  by_cases h4416 : i < 4448
  · exact orbitInterval block4416 (by omega) (by omega)
  by_cases h4448 : i < 4480
  · exact orbitInterval block4448 (by omega) (by omega)
  by_cases h4480 : i < 4512
  · exact orbitInterval block4480 (by omega) (by omega)
  by_cases h4512 : i < 4544
  · exact orbitInterval block4512 (by omega) (by omega)
  by_cases h4544 : i < 4576
  · exact orbitInterval block4544 (by omega) (by omega)
  exact orbitInterval block4576 (by omega) (by omega)

end RyserConjecture.Replay
