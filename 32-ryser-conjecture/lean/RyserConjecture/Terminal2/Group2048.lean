import RyserConjecture.Terminal2.Data

namespace RyserConjecture.Replay

set_option maxRecDepth 100000

set_option maxHeartbeats 0

private theorem block2048 : ((List.range 32).all fun j => terminalCheck2 (2048+j)) = true := by decide +kernel

private theorem block2080 : ((List.range 32).all fun j => terminalCheck2 (2080+j)) = true := by decide +kernel

private theorem block2112 : ((List.range 32).all fun j => terminalCheck2 (2112+j)) = true := by decide +kernel

private theorem block2144 : ((List.range 32).all fun j => terminalCheck2 (2144+j)) = true := by decide +kernel

private theorem block2176 : ((List.range 32).all fun j => terminalCheck2 (2176+j)) = true := by decide +kernel

private theorem block2208 : ((List.range 32).all fun j => terminalCheck2 (2208+j)) = true := by decide +kernel

private theorem block2240 : ((List.range 32).all fun j => terminalCheck2 (2240+j)) = true := by decide +kernel

private theorem block2272 : ((List.range 32).all fun j => terminalCheck2 (2272+j)) = true := by decide +kernel

private theorem block2304 : ((List.range 32).all fun j => terminalCheck2 (2304+j)) = true := by decide +kernel

private theorem block2336 : ((List.range 32).all fun j => terminalCheck2 (2336+j)) = true := by decide +kernel

private theorem block2368 : ((List.range 32).all fun j => terminalCheck2 (2368+j)) = true := by decide +kernel

private theorem block2400 : ((List.range 32).all fun j => terminalCheck2 (2400+j)) = true := by decide +kernel

private theorem block2432 : ((List.range 32).all fun j => terminalCheck2 (2432+j)) = true := by decide +kernel

private theorem block2464 : ((List.range 32).all fun j => terminalCheck2 (2464+j)) = true := by decide +kernel

private theorem block2496 : ((List.range 32).all fun j => terminalCheck2 (2496+j)) = true := by decide +kernel

private theorem block2528 : ((List.range 32).all fun j => terminalCheck2 (2528+j)) = true := by decide +kernel

theorem term2Group2048 (i : Nat) (lo : 2048 ≤ i) (hi : i < 2560) : terminalCheck2 i = true := by
  by_cases h2048 : i < 2080
  · exact orbitInterval block2048 (by omega) (by omega)
  by_cases h2080 : i < 2112
  · exact orbitInterval block2080 (by omega) (by omega)
  by_cases h2112 : i < 2144
  · exact orbitInterval block2112 (by omega) (by omega)
  by_cases h2144 : i < 2176
  · exact orbitInterval block2144 (by omega) (by omega)
  by_cases h2176 : i < 2208
  · exact orbitInterval block2176 (by omega) (by omega)
  by_cases h2208 : i < 2240
  · exact orbitInterval block2208 (by omega) (by omega)
  by_cases h2240 : i < 2272
  · exact orbitInterval block2240 (by omega) (by omega)
  by_cases h2272 : i < 2304
  · exact orbitInterval block2272 (by omega) (by omega)
  by_cases h2304 : i < 2336
  · exact orbitInterval block2304 (by omega) (by omega)
  by_cases h2336 : i < 2368
  · exact orbitInterval block2336 (by omega) (by omega)
  by_cases h2368 : i < 2400
  · exact orbitInterval block2368 (by omega) (by omega)
  by_cases h2400 : i < 2432
  · exact orbitInterval block2400 (by omega) (by omega)
  by_cases h2432 : i < 2464
  · exact orbitInterval block2432 (by omega) (by omega)
  by_cases h2464 : i < 2496
  · exact orbitInterval block2464 (by omega) (by omega)
  by_cases h2496 : i < 2528
  · exact orbitInterval block2496 (by omega) (by omega)
  exact orbitInterval block2528 (by omega) (by omega)

end RyserConjecture.Replay
