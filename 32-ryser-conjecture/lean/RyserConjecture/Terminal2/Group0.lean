import RyserConjecture.Terminal2.Data

namespace RyserConjecture.Replay

set_option maxRecDepth 100000

set_option maxHeartbeats 0

private theorem block0 : ((List.range 32).all fun j => terminalCheck2 (0+j)) = true := by decide +kernel

private theorem block32 : ((List.range 32).all fun j => terminalCheck2 (32+j)) = true := by decide +kernel

private theorem block64 : ((List.range 32).all fun j => terminalCheck2 (64+j)) = true := by decide +kernel

private theorem block96 : ((List.range 32).all fun j => terminalCheck2 (96+j)) = true := by decide +kernel

private theorem block128 : ((List.range 32).all fun j => terminalCheck2 (128+j)) = true := by decide +kernel

private theorem block160 : ((List.range 32).all fun j => terminalCheck2 (160+j)) = true := by decide +kernel

private theorem block192 : ((List.range 32).all fun j => terminalCheck2 (192+j)) = true := by decide +kernel

private theorem block224 : ((List.range 32).all fun j => terminalCheck2 (224+j)) = true := by decide +kernel

private theorem block256 : ((List.range 32).all fun j => terminalCheck2 (256+j)) = true := by decide +kernel

private theorem block288 : ((List.range 32).all fun j => terminalCheck2 (288+j)) = true := by decide +kernel

private theorem block320 : ((List.range 32).all fun j => terminalCheck2 (320+j)) = true := by decide +kernel

private theorem block352 : ((List.range 32).all fun j => terminalCheck2 (352+j)) = true := by decide +kernel

private theorem block384 : ((List.range 32).all fun j => terminalCheck2 (384+j)) = true := by decide +kernel

private theorem block416 : ((List.range 32).all fun j => terminalCheck2 (416+j)) = true := by decide +kernel

private theorem block448 : ((List.range 32).all fun j => terminalCheck2 (448+j)) = true := by decide +kernel

private theorem block480 : ((List.range 32).all fun j => terminalCheck2 (480+j)) = true := by decide +kernel

theorem term2Group0 (i : Nat) (lo : 0 ≤ i) (hi : i < 512) : terminalCheck2 i = true := by
  by_cases h0 : i < 32
  · exact orbitInterval block0 (by omega) (by omega)
  by_cases h32 : i < 64
  · exact orbitInterval block32 (by omega) (by omega)
  by_cases h64 : i < 96
  · exact orbitInterval block64 (by omega) (by omega)
  by_cases h96 : i < 128
  · exact orbitInterval block96 (by omega) (by omega)
  by_cases h128 : i < 160
  · exact orbitInterval block128 (by omega) (by omega)
  by_cases h160 : i < 192
  · exact orbitInterval block160 (by omega) (by omega)
  by_cases h192 : i < 224
  · exact orbitInterval block192 (by omega) (by omega)
  by_cases h224 : i < 256
  · exact orbitInterval block224 (by omega) (by omega)
  by_cases h256 : i < 288
  · exact orbitInterval block256 (by omega) (by omega)
  by_cases h288 : i < 320
  · exact orbitInterval block288 (by omega) (by omega)
  by_cases h320 : i < 352
  · exact orbitInterval block320 (by omega) (by omega)
  by_cases h352 : i < 384
  · exact orbitInterval block352 (by omega) (by omega)
  by_cases h384 : i < 416
  · exact orbitInterval block384 (by omega) (by omega)
  by_cases h416 : i < 448
  · exact orbitInterval block416 (by omega) (by omega)
  by_cases h448 : i < 480
  · exact orbitInterval block448 (by omega) (by omega)
  exact orbitInterval block480 (by omega) (by omega)

end RyserConjecture.Replay
