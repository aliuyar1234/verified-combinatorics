import RyserConjecture.Terminal4.Data

namespace RyserConjecture.Replay

set_option maxRecDepth 100000

set_option maxHeartbeats 0

private theorem block512 : ((List.range 32).all fun j => terminalCheck4 (512+j)) = true := by decide +kernel

private theorem block544 : ((List.range 32).all fun j => terminalCheck4 (544+j)) = true := by decide +kernel

private theorem block576 : ((List.range 32).all fun j => terminalCheck4 (576+j)) = true := by decide +kernel

private theorem block608 : ((List.range 32).all fun j => terminalCheck4 (608+j)) = true := by decide +kernel

private theorem block640 : ((List.range 32).all fun j => terminalCheck4 (640+j)) = true := by decide +kernel

private theorem block672 : ((List.range 32).all fun j => terminalCheck4 (672+j)) = true := by decide +kernel

private theorem block704 : ((List.range 32).all fun j => terminalCheck4 (704+j)) = true := by decide +kernel

private theorem block736 : ((List.range 32).all fun j => terminalCheck4 (736+j)) = true := by decide +kernel

private theorem block768 : ((List.range 32).all fun j => terminalCheck4 (768+j)) = true := by decide +kernel

private theorem block800 : ((List.range 32).all fun j => terminalCheck4 (800+j)) = true := by decide +kernel

private theorem block832 : ((List.range 32).all fun j => terminalCheck4 (832+j)) = true := by decide +kernel

private theorem block864 : ((List.range 32).all fun j => terminalCheck4 (864+j)) = true := by decide +kernel

private theorem block896 : ((List.range 32).all fun j => terminalCheck4 (896+j)) = true := by decide +kernel

private theorem block928 : ((List.range 32).all fun j => terminalCheck4 (928+j)) = true := by decide +kernel

private theorem block960 : ((List.range 32).all fun j => terminalCheck4 (960+j)) = true := by decide +kernel

private theorem block992 : ((List.range 32).all fun j => terminalCheck4 (992+j)) = true := by decide +kernel

theorem term4Group512 (i : Nat) (lo : 512 ≤ i) (hi : i < 1024) : terminalCheck4 i = true := by
  by_cases h512 : i < 544
  · exact orbitInterval block512 (by omega) (by omega)
  by_cases h544 : i < 576
  · exact orbitInterval block544 (by omega) (by omega)
  by_cases h576 : i < 608
  · exact orbitInterval block576 (by omega) (by omega)
  by_cases h608 : i < 640
  · exact orbitInterval block608 (by omega) (by omega)
  by_cases h640 : i < 672
  · exact orbitInterval block640 (by omega) (by omega)
  by_cases h672 : i < 704
  · exact orbitInterval block672 (by omega) (by omega)
  by_cases h704 : i < 736
  · exact orbitInterval block704 (by omega) (by omega)
  by_cases h736 : i < 768
  · exact orbitInterval block736 (by omega) (by omega)
  by_cases h768 : i < 800
  · exact orbitInterval block768 (by omega) (by omega)
  by_cases h800 : i < 832
  · exact orbitInterval block800 (by omega) (by omega)
  by_cases h832 : i < 864
  · exact orbitInterval block832 (by omega) (by omega)
  by_cases h864 : i < 896
  · exact orbitInterval block864 (by omega) (by omega)
  by_cases h896 : i < 928
  · exact orbitInterval block896 (by omega) (by omega)
  by_cases h928 : i < 960
  · exact orbitInterval block928 (by omega) (by omega)
  by_cases h960 : i < 992
  · exact orbitInterval block960 (by omega) (by omega)
  exact orbitInterval block992 (by omega) (by omega)

end RyserConjecture.Replay
