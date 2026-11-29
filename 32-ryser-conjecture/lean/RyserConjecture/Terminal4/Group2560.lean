import RyserConjecture.Terminal4.Data

namespace RyserConjecture.Replay

set_option maxRecDepth 100000

set_option maxHeartbeats 0

private theorem block2560 : ((List.range 32).all fun j => terminalCheck4 (2560+j)) = true := by decide +kernel

private theorem block2592 : ((List.range 32).all fun j => terminalCheck4 (2592+j)) = true := by decide +kernel

private theorem block2624 : ((List.range 32).all fun j => terminalCheck4 (2624+j)) = true := by decide +kernel

private theorem block2656 : ((List.range 32).all fun j => terminalCheck4 (2656+j)) = true := by decide +kernel

private theorem block2688 : ((List.range 32).all fun j => terminalCheck4 (2688+j)) = true := by decide +kernel

private theorem block2720 : ((List.range 32).all fun j => terminalCheck4 (2720+j)) = true := by decide +kernel

private theorem block2752 : ((List.range 32).all fun j => terminalCheck4 (2752+j)) = true := by decide +kernel

private theorem block2784 : ((List.range 32).all fun j => terminalCheck4 (2784+j)) = true := by decide +kernel

private theorem block2816 : ((List.range 32).all fun j => terminalCheck4 (2816+j)) = true := by decide +kernel

private theorem block2848 : ((List.range 32).all fun j => terminalCheck4 (2848+j)) = true := by decide +kernel

private theorem block2880 : ((List.range 32).all fun j => terminalCheck4 (2880+j)) = true := by decide +kernel

private theorem block2912 : ((List.range 32).all fun j => terminalCheck4 (2912+j)) = true := by decide +kernel

private theorem block2944 : ((List.range 32).all fun j => terminalCheck4 (2944+j)) = true := by decide +kernel

private theorem block2976 : ((List.range 32).all fun j => terminalCheck4 (2976+j)) = true := by decide +kernel

private theorem block3008 : ((List.range 32).all fun j => terminalCheck4 (3008+j)) = true := by decide +kernel

private theorem block3040 : ((List.range 32).all fun j => terminalCheck4 (3040+j)) = true := by decide +kernel

theorem term4Group2560 (i : Nat) (lo : 2560 ≤ i) (hi : i < 3072) : terminalCheck4 i = true := by
  by_cases h2560 : i < 2592
  · exact orbitInterval block2560 (by omega) (by omega)
  by_cases h2592 : i < 2624
  · exact orbitInterval block2592 (by omega) (by omega)
  by_cases h2624 : i < 2656
  · exact orbitInterval block2624 (by omega) (by omega)
  by_cases h2656 : i < 2688
  · exact orbitInterval block2656 (by omega) (by omega)
  by_cases h2688 : i < 2720
  · exact orbitInterval block2688 (by omega) (by omega)
  by_cases h2720 : i < 2752
  · exact orbitInterval block2720 (by omega) (by omega)
  by_cases h2752 : i < 2784
  · exact orbitInterval block2752 (by omega) (by omega)
  by_cases h2784 : i < 2816
  · exact orbitInterval block2784 (by omega) (by omega)
  by_cases h2816 : i < 2848
  · exact orbitInterval block2816 (by omega) (by omega)
  by_cases h2848 : i < 2880
  · exact orbitInterval block2848 (by omega) (by omega)
  by_cases h2880 : i < 2912
  · exact orbitInterval block2880 (by omega) (by omega)
  by_cases h2912 : i < 2944
  · exact orbitInterval block2912 (by omega) (by omega)
  by_cases h2944 : i < 2976
  · exact orbitInterval block2944 (by omega) (by omega)
  by_cases h2976 : i < 3008
  · exact orbitInterval block2976 (by omega) (by omega)
  by_cases h3008 : i < 3040
  · exact orbitInterval block3008 (by omega) (by omega)
  exact orbitInterval block3040 (by omega) (by omega)

end RyserConjecture.Replay
