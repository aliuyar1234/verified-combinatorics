import RyserConjecture.Terminal4.Data

namespace RyserConjecture.Replay

set_option maxRecDepth 100000

set_option maxHeartbeats 0

private theorem block5120 : ((List.range 32).all fun j => terminalCheck4 (5120+j)) = true := by decide +kernel

private theorem block5152 : ((List.range 32).all fun j => terminalCheck4 (5152+j)) = true := by decide +kernel

private theorem block5184 : ((List.range 32).all fun j => terminalCheck4 (5184+j)) = true := by decide +kernel

private theorem block5216 : ((List.range 32).all fun j => terminalCheck4 (5216+j)) = true := by decide +kernel

private theorem block5248 : ((List.range 32).all fun j => terminalCheck4 (5248+j)) = true := by decide +kernel

private theorem block5280 : ((List.range 32).all fun j => terminalCheck4 (5280+j)) = true := by decide +kernel

private theorem block5312 : ((List.range 32).all fun j => terminalCheck4 (5312+j)) = true := by decide +kernel

private theorem block5344 : ((List.range 32).all fun j => terminalCheck4 (5344+j)) = true := by decide +kernel

private theorem block5376 : ((List.range 32).all fun j => terminalCheck4 (5376+j)) = true := by decide +kernel

private theorem block5408 : ((List.range 32).all fun j => terminalCheck4 (5408+j)) = true := by decide +kernel

private theorem block5440 : ((List.range 32).all fun j => terminalCheck4 (5440+j)) = true := by decide +kernel

private theorem block5472 : ((List.range 32).all fun j => terminalCheck4 (5472+j)) = true := by decide +kernel

private theorem block5504 : ((List.range 32).all fun j => terminalCheck4 (5504+j)) = true := by decide +kernel

private theorem block5536 : ((List.range 32).all fun j => terminalCheck4 (5536+j)) = true := by decide +kernel

private theorem block5568 : ((List.range 32).all fun j => terminalCheck4 (5568+j)) = true := by decide +kernel

private theorem block5600 : ((List.range 32).all fun j => terminalCheck4 (5600+j)) = true := by decide +kernel

theorem term4Group5120 (i : Nat) (lo : 5120 ≤ i) (hi : i < 5632) : terminalCheck4 i = true := by
  by_cases h5120 : i < 5152
  · exact orbitInterval block5120 (by omega) (by omega)
  by_cases h5152 : i < 5184
  · exact orbitInterval block5152 (by omega) (by omega)
  by_cases h5184 : i < 5216
  · exact orbitInterval block5184 (by omega) (by omega)
  by_cases h5216 : i < 5248
  · exact orbitInterval block5216 (by omega) (by omega)
  by_cases h5248 : i < 5280
  · exact orbitInterval block5248 (by omega) (by omega)
  by_cases h5280 : i < 5312
  · exact orbitInterval block5280 (by omega) (by omega)
  by_cases h5312 : i < 5344
  · exact orbitInterval block5312 (by omega) (by omega)
  by_cases h5344 : i < 5376
  · exact orbitInterval block5344 (by omega) (by omega)
  by_cases h5376 : i < 5408
  · exact orbitInterval block5376 (by omega) (by omega)
  by_cases h5408 : i < 5440
  · exact orbitInterval block5408 (by omega) (by omega)
  by_cases h5440 : i < 5472
  · exact orbitInterval block5440 (by omega) (by omega)
  by_cases h5472 : i < 5504
  · exact orbitInterval block5472 (by omega) (by omega)
  by_cases h5504 : i < 5536
  · exact orbitInterval block5504 (by omega) (by omega)
  by_cases h5536 : i < 5568
  · exact orbitInterval block5536 (by omega) (by omega)
  by_cases h5568 : i < 5600
  · exact orbitInterval block5568 (by omega) (by omega)
  exact orbitInterval block5600 (by omega) (by omega)

end RyserConjecture.Replay
