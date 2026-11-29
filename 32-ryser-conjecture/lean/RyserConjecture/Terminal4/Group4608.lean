import RyserConjecture.Terminal4.Data

namespace RyserConjecture.Replay

set_option maxRecDepth 100000

set_option maxHeartbeats 0

private theorem block4608 : ((List.range 32).all fun j => terminalCheck4 (4608+j)) = true := by decide +kernel

private theorem block4640 : ((List.range 32).all fun j => terminalCheck4 (4640+j)) = true := by decide +kernel

private theorem block4672 : ((List.range 32).all fun j => terminalCheck4 (4672+j)) = true := by decide +kernel

private theorem block4704 : ((List.range 32).all fun j => terminalCheck4 (4704+j)) = true := by decide +kernel

private theorem block4736 : ((List.range 32).all fun j => terminalCheck4 (4736+j)) = true := by decide +kernel

private theorem block4768 : ((List.range 32).all fun j => terminalCheck4 (4768+j)) = true := by decide +kernel

private theorem block4800 : ((List.range 32).all fun j => terminalCheck4 (4800+j)) = true := by decide +kernel

private theorem block4832 : ((List.range 32).all fun j => terminalCheck4 (4832+j)) = true := by decide +kernel

private theorem block4864 : ((List.range 32).all fun j => terminalCheck4 (4864+j)) = true := by decide +kernel

private theorem block4896 : ((List.range 32).all fun j => terminalCheck4 (4896+j)) = true := by decide +kernel

private theorem block4928 : ((List.range 32).all fun j => terminalCheck4 (4928+j)) = true := by decide +kernel

private theorem block4960 : ((List.range 32).all fun j => terminalCheck4 (4960+j)) = true := by decide +kernel

private theorem block4992 : ((List.range 32).all fun j => terminalCheck4 (4992+j)) = true := by decide +kernel

private theorem block5024 : ((List.range 32).all fun j => terminalCheck4 (5024+j)) = true := by decide +kernel

private theorem block5056 : ((List.range 32).all fun j => terminalCheck4 (5056+j)) = true := by decide +kernel

private theorem block5088 : ((List.range 32).all fun j => terminalCheck4 (5088+j)) = true := by decide +kernel

theorem term4Group4608 (i : Nat) (lo : 4608 ≤ i) (hi : i < 5120) : terminalCheck4 i = true := by
  by_cases h4608 : i < 4640
  · exact orbitInterval block4608 (by omega) (by omega)
  by_cases h4640 : i < 4672
  · exact orbitInterval block4640 (by omega) (by omega)
  by_cases h4672 : i < 4704
  · exact orbitInterval block4672 (by omega) (by omega)
  by_cases h4704 : i < 4736
  · exact orbitInterval block4704 (by omega) (by omega)
  by_cases h4736 : i < 4768
  · exact orbitInterval block4736 (by omega) (by omega)
  by_cases h4768 : i < 4800
  · exact orbitInterval block4768 (by omega) (by omega)
  by_cases h4800 : i < 4832
  · exact orbitInterval block4800 (by omega) (by omega)
  by_cases h4832 : i < 4864
  · exact orbitInterval block4832 (by omega) (by omega)
  by_cases h4864 : i < 4896
  · exact orbitInterval block4864 (by omega) (by omega)
  by_cases h4896 : i < 4928
  · exact orbitInterval block4896 (by omega) (by omega)
  by_cases h4928 : i < 4960
  · exact orbitInterval block4928 (by omega) (by omega)
  by_cases h4960 : i < 4992
  · exact orbitInterval block4960 (by omega) (by omega)
  by_cases h4992 : i < 5024
  · exact orbitInterval block4992 (by omega) (by omega)
  by_cases h5024 : i < 5056
  · exact orbitInterval block5024 (by omega) (by omega)
  by_cases h5056 : i < 5088
  · exact orbitInterval block5056 (by omega) (by omega)
  exact orbitInterval block5088 (by omega) (by omega)

end RyserConjecture.Replay
