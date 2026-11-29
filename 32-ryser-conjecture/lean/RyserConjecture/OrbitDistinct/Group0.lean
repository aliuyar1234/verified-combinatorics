import RyserConjecture.OrbitDistinct.Data

namespace RyserConjecture.Replay.OrbitInvariant

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem verify0 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (0+t)) = true := by decide +kernel

private theorem verify16 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (16+t)) = true := by decide +kernel

private theorem verify32 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (32+t)) = true := by decide +kernel

private theorem verify48 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (48+t)) = true := by decide +kernel

private theorem verify64 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (64+t)) = true := by decide +kernel

private theorem verify80 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (80+t)) = true := by decide +kernel

private theorem verify96 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (96+t)) = true := by decide +kernel

private theorem verify112 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (112+t)) = true := by decide +kernel

private theorem verify128 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (128+t)) = true := by decide +kernel

private theorem verify144 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (144+t)) = true := by decide +kernel

private theorem verify160 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (160+t)) = true := by decide +kernel

private theorem verify176 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (176+t)) = true := by decide +kernel

private theorem verify192 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (192+t)) = true := by decide +kernel

private theorem verify208 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (208+t)) = true := by decide +kernel

private theorem verify224 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (224+t)) = true := by decide +kernel

private theorem verify240 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (240+t)) = true := by decide +kernel

theorem ids0 (j : Nat) (lo : 0 ≤ j) (hi : j < 256) : identify (orbitBoard6 j) = j := by
  apply beq_iff_eq.mp
  by_cases h0 : j < 16
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify0 (by omega) (by omega)
  by_cases h16 : j < 32
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify16 (by omega) (by omega)
  by_cases h32 : j < 48
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify32 (by omega) (by omega)
  by_cases h48 : j < 64
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify48 (by omega) (by omega)
  by_cases h64 : j < 80
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify64 (by omega) (by omega)
  by_cases h80 : j < 96
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify80 (by omega) (by omega)
  by_cases h96 : j < 112
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify96 (by omega) (by omega)
  by_cases h112 : j < 128
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify112 (by omega) (by omega)
  by_cases h128 : j < 144
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify128 (by omega) (by omega)
  by_cases h144 : j < 160
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify144 (by omega) (by omega)
  by_cases h160 : j < 176
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify160 (by omega) (by omega)
  by_cases h176 : j < 192
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify176 (by omega) (by omega)
  by_cases h192 : j < 208
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify192 (by omega) (by omega)
  by_cases h208 : j < 224
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify208 (by omega) (by omega)
  by_cases h224 : j < 240
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify224 (by omega) (by omega)
  exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify240 (by omega) (by omega)

end RyserConjecture.Replay.OrbitInvariant
