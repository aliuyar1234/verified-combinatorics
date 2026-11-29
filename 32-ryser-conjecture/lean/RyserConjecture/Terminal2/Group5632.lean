import RyserConjecture.Terminal2.Data

namespace RyserConjecture.Replay

set_option maxRecDepth 100000

set_option maxHeartbeats 0

private theorem block5632 : ((List.range 32).all fun j => terminalCheck2 (5632+j)) = true := by decide +kernel

private theorem block5664 : ((List.range 32).all fun j => terminalCheck2 (5664+j)) = true := by decide +kernel

private theorem block5696 : ((List.range 32).all fun j => terminalCheck2 (5696+j)) = true := by decide +kernel

private theorem block5728 : ((List.range 32).all fun j => terminalCheck2 (5728+j)) = true := by decide +kernel

private theorem block5760 : ((List.range 32).all fun j => terminalCheck2 (5760+j)) = true := by decide +kernel

private theorem block5792 : ((List.range 32).all fun j => terminalCheck2 (5792+j)) = true := by decide +kernel

private theorem block5824 : ((List.range 32).all fun j => terminalCheck2 (5824+j)) = true := by decide +kernel

private theorem block5856 : ((List.range 32).all fun j => terminalCheck2 (5856+j)) = true := by decide +kernel

private theorem block5888 : ((List.range 31).all fun j => terminalCheck2 (5888+j)) = true := by decide +kernel

theorem term2Group5632 (i : Nat) (lo : 5632 ≤ i) (hi : i < 5919) : terminalCheck2 i = true := by
  by_cases h5632 : i < 5664
  · exact orbitInterval block5632 (by omega) (by omega)
  by_cases h5664 : i < 5696
  · exact orbitInterval block5664 (by omega) (by omega)
  by_cases h5696 : i < 5728
  · exact orbitInterval block5696 (by omega) (by omega)
  by_cases h5728 : i < 5760
  · exact orbitInterval block5728 (by omega) (by omega)
  by_cases h5760 : i < 5792
  · exact orbitInterval block5760 (by omega) (by omega)
  by_cases h5792 : i < 5824
  · exact orbitInterval block5792 (by omega) (by omega)
  by_cases h5824 : i < 5856
  · exact orbitInterval block5824 (by omega) (by omega)
  by_cases h5856 : i < 5888
  · exact orbitInterval block5856 (by omega) (by omega)
  exact orbitInterval block5888 (by omega) (by omega)

end RyserConjecture.Replay
