import RyserConjecture.Terminal4.Data

namespace RyserConjecture.Replay

set_option maxRecDepth 100000

set_option maxHeartbeats 0

private theorem block1024 : ((List.range 32).all fun j => terminalCheck4 (1024+j)) = true := by decide +kernel

private theorem block1056 : ((List.range 32).all fun j => terminalCheck4 (1056+j)) = true := by decide +kernel

private theorem block1088 : ((List.range 32).all fun j => terminalCheck4 (1088+j)) = true := by decide +kernel

private theorem block1120 : ((List.range 32).all fun j => terminalCheck4 (1120+j)) = true := by decide +kernel

private theorem block1152 : ((List.range 32).all fun j => terminalCheck4 (1152+j)) = true := by decide +kernel

private theorem block1184 : ((List.range 32).all fun j => terminalCheck4 (1184+j)) = true := by decide +kernel

private theorem block1216 : ((List.range 32).all fun j => terminalCheck4 (1216+j)) = true := by decide +kernel

private theorem block1248 : ((List.range 32).all fun j => terminalCheck4 (1248+j)) = true := by decide +kernel

private theorem block1280 : ((List.range 32).all fun j => terminalCheck4 (1280+j)) = true := by decide +kernel

private theorem block1312 : ((List.range 32).all fun j => terminalCheck4 (1312+j)) = true := by decide +kernel

private theorem block1344 : ((List.range 32).all fun j => terminalCheck4 (1344+j)) = true := by decide +kernel

private theorem block1376 : ((List.range 32).all fun j => terminalCheck4 (1376+j)) = true := by decide +kernel

private theorem block1408 : ((List.range 32).all fun j => terminalCheck4 (1408+j)) = true := by decide +kernel

private theorem block1440 : ((List.range 32).all fun j => terminalCheck4 (1440+j)) = true := by decide +kernel

private theorem block1472 : ((List.range 32).all fun j => terminalCheck4 (1472+j)) = true := by decide +kernel

private theorem block1504 : ((List.range 32).all fun j => terminalCheck4 (1504+j)) = true := by decide +kernel

theorem term4Group1024 (i : Nat) (lo : 1024 ≤ i) (hi : i < 1536) : terminalCheck4 i = true := by
  by_cases h1024 : i < 1056
  · exact orbitInterval block1024 (by omega) (by omega)
  by_cases h1056 : i < 1088
  · exact orbitInterval block1056 (by omega) (by omega)
  by_cases h1088 : i < 1120
  · exact orbitInterval block1088 (by omega) (by omega)
  by_cases h1120 : i < 1152
  · exact orbitInterval block1120 (by omega) (by omega)
  by_cases h1152 : i < 1184
  · exact orbitInterval block1152 (by omega) (by omega)
  by_cases h1184 : i < 1216
  · exact orbitInterval block1184 (by omega) (by omega)
  by_cases h1216 : i < 1248
  · exact orbitInterval block1216 (by omega) (by omega)
  by_cases h1248 : i < 1280
  · exact orbitInterval block1248 (by omega) (by omega)
  by_cases h1280 : i < 1312
  · exact orbitInterval block1280 (by omega) (by omega)
  by_cases h1312 : i < 1344
  · exact orbitInterval block1312 (by omega) (by omega)
  by_cases h1344 : i < 1376
  · exact orbitInterval block1344 (by omega) (by omega)
  by_cases h1376 : i < 1408
  · exact orbitInterval block1376 (by omega) (by omega)
  by_cases h1408 : i < 1440
  · exact orbitInterval block1408 (by omega) (by omega)
  by_cases h1440 : i < 1472
  · exact orbitInterval block1440 (by omega) (by omega)
  by_cases h1472 : i < 1504
  · exact orbitInterval block1472 (by omega) (by omega)
  exact orbitInterval block1504 (by omega) (by omega)

end RyserConjecture.Replay
