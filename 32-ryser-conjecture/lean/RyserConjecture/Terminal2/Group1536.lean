import RyserConjecture.Terminal2.Data

namespace RyserConjecture.Replay

set_option maxRecDepth 100000

set_option maxHeartbeats 0

private theorem block1536 : ((List.range 32).all fun j => terminalCheck2 (1536+j)) = true := by decide +kernel

private theorem block1568 : ((List.range 32).all fun j => terminalCheck2 (1568+j)) = true := by decide +kernel

private theorem block1600 : ((List.range 32).all fun j => terminalCheck2 (1600+j)) = true := by decide +kernel

private theorem block1632 : ((List.range 32).all fun j => terminalCheck2 (1632+j)) = true := by decide +kernel

private theorem block1664 : ((List.range 32).all fun j => terminalCheck2 (1664+j)) = true := by decide +kernel

private theorem block1696 : ((List.range 32).all fun j => terminalCheck2 (1696+j)) = true := by decide +kernel

private theorem block1728 : ((List.range 32).all fun j => terminalCheck2 (1728+j)) = true := by decide +kernel

private theorem block1760 : ((List.range 32).all fun j => terminalCheck2 (1760+j)) = true := by decide +kernel

private theorem block1792 : ((List.range 32).all fun j => terminalCheck2 (1792+j)) = true := by decide +kernel

private theorem block1824 : ((List.range 32).all fun j => terminalCheck2 (1824+j)) = true := by decide +kernel

private theorem block1856 : ((List.range 32).all fun j => terminalCheck2 (1856+j)) = true := by decide +kernel

private theorem block1888 : ((List.range 32).all fun j => terminalCheck2 (1888+j)) = true := by decide +kernel

private theorem block1920 : ((List.range 32).all fun j => terminalCheck2 (1920+j)) = true := by decide +kernel

private theorem block1952 : ((List.range 32).all fun j => terminalCheck2 (1952+j)) = true := by decide +kernel

private theorem block1984 : ((List.range 32).all fun j => terminalCheck2 (1984+j)) = true := by decide +kernel

private theorem block2016 : ((List.range 32).all fun j => terminalCheck2 (2016+j)) = true := by decide +kernel

theorem term2Group1536 (i : Nat) (lo : 1536 ≤ i) (hi : i < 2048) : terminalCheck2 i = true := by
  by_cases h1536 : i < 1568
  · exact orbitInterval block1536 (by omega) (by omega)
  by_cases h1568 : i < 1600
  · exact orbitInterval block1568 (by omega) (by omega)
  by_cases h1600 : i < 1632
  · exact orbitInterval block1600 (by omega) (by omega)
  by_cases h1632 : i < 1664
  · exact orbitInterval block1632 (by omega) (by omega)
  by_cases h1664 : i < 1696
  · exact orbitInterval block1664 (by omega) (by omega)
  by_cases h1696 : i < 1728
  · exact orbitInterval block1696 (by omega) (by omega)
  by_cases h1728 : i < 1760
  · exact orbitInterval block1728 (by omega) (by omega)
  by_cases h1760 : i < 1792
  · exact orbitInterval block1760 (by omega) (by omega)
  by_cases h1792 : i < 1824
  · exact orbitInterval block1792 (by omega) (by omega)
  by_cases h1824 : i < 1856
  · exact orbitInterval block1824 (by omega) (by omega)
  by_cases h1856 : i < 1888
  · exact orbitInterval block1856 (by omega) (by omega)
  by_cases h1888 : i < 1920
  · exact orbitInterval block1888 (by omega) (by omega)
  by_cases h1920 : i < 1952
  · exact orbitInterval block1920 (by omega) (by omega)
  by_cases h1952 : i < 1984
  · exact orbitInterval block1952 (by omega) (by omega)
  by_cases h1984 : i < 2016
  · exact orbitInterval block1984 (by omega) (by omega)
  exact orbitInterval block2016 (by omega) (by omega)

end RyserConjecture.Replay
