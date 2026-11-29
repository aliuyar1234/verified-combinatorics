import RyserConjecture.Terminal4.Data

namespace RyserConjecture.Replay

set_option maxRecDepth 100000

set_option maxHeartbeats 0

private theorem block3584 : ((List.range 32).all fun j => terminalCheck4 (3584+j)) = true := by decide +kernel

private theorem block3616 : ((List.range 32).all fun j => terminalCheck4 (3616+j)) = true := by decide +kernel

private theorem block3648 : ((List.range 32).all fun j => terminalCheck4 (3648+j)) = true := by decide +kernel

private theorem block3680 : ((List.range 32).all fun j => terminalCheck4 (3680+j)) = true := by decide +kernel

private theorem block3712 : ((List.range 32).all fun j => terminalCheck4 (3712+j)) = true := by decide +kernel

private theorem block3744 : ((List.range 32).all fun j => terminalCheck4 (3744+j)) = true := by decide +kernel

private theorem block3776 : ((List.range 32).all fun j => terminalCheck4 (3776+j)) = true := by decide +kernel

private theorem block3808 : ((List.range 32).all fun j => terminalCheck4 (3808+j)) = true := by decide +kernel

private theorem block3840 : ((List.range 32).all fun j => terminalCheck4 (3840+j)) = true := by decide +kernel

private theorem block3872 : ((List.range 32).all fun j => terminalCheck4 (3872+j)) = true := by decide +kernel

private theorem block3904 : ((List.range 32).all fun j => terminalCheck4 (3904+j)) = true := by decide +kernel

private theorem block3936 : ((List.range 32).all fun j => terminalCheck4 (3936+j)) = true := by decide +kernel

private theorem block3968 : ((List.range 32).all fun j => terminalCheck4 (3968+j)) = true := by decide +kernel

private theorem block4000 : ((List.range 32).all fun j => terminalCheck4 (4000+j)) = true := by decide +kernel

private theorem block4032 : ((List.range 32).all fun j => terminalCheck4 (4032+j)) = true := by decide +kernel

private theorem block4064 : ((List.range 32).all fun j => terminalCheck4 (4064+j)) = true := by decide +kernel

theorem term4Group3584 (i : Nat) (lo : 3584 ≤ i) (hi : i < 4096) : terminalCheck4 i = true := by
  by_cases h3584 : i < 3616
  · exact orbitInterval block3584 (by omega) (by omega)
  by_cases h3616 : i < 3648
  · exact orbitInterval block3616 (by omega) (by omega)
  by_cases h3648 : i < 3680
  · exact orbitInterval block3648 (by omega) (by omega)
  by_cases h3680 : i < 3712
  · exact orbitInterval block3680 (by omega) (by omega)
  by_cases h3712 : i < 3744
  · exact orbitInterval block3712 (by omega) (by omega)
  by_cases h3744 : i < 3776
  · exact orbitInterval block3744 (by omega) (by omega)
  by_cases h3776 : i < 3808
  · exact orbitInterval block3776 (by omega) (by omega)
  by_cases h3808 : i < 3840
  · exact orbitInterval block3808 (by omega) (by omega)
  by_cases h3840 : i < 3872
  · exact orbitInterval block3840 (by omega) (by omega)
  by_cases h3872 : i < 3904
  · exact orbitInterval block3872 (by omega) (by omega)
  by_cases h3904 : i < 3936
  · exact orbitInterval block3904 (by omega) (by omega)
  by_cases h3936 : i < 3968
  · exact orbitInterval block3936 (by omega) (by omega)
  by_cases h3968 : i < 4000
  · exact orbitInterval block3968 (by omega) (by omega)
  by_cases h4000 : i < 4032
  · exact orbitInterval block4000 (by omega) (by omega)
  by_cases h4032 : i < 4064
  · exact orbitInterval block4032 (by omega) (by omega)
  exact orbitInterval block4064 (by omega) (by omega)

end RyserConjecture.Replay
