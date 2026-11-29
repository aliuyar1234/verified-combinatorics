import RyserConjecture.OrbitDistinct.Data

namespace RyserConjecture.Replay.OrbitInvariant

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem verify2816 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2816+t)) = true := by decide +kernel

private theorem verify2832 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2832+t)) = true := by decide +kernel

private theorem verify2848 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2848+t)) = true := by decide +kernel

private theorem verify2864 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2864+t)) = true := by decide +kernel

private theorem verify2880 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2880+t)) = true := by decide +kernel

private theorem verify2896 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2896+t)) = true := by decide +kernel

private theorem verify2912 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2912+t)) = true := by decide +kernel

private theorem verify2928 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2928+t)) = true := by decide +kernel

private theorem verify2944 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2944+t)) = true := by decide +kernel

private theorem verify2960 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2960+t)) = true := by decide +kernel

private theorem verify2976 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2976+t)) = true := by decide +kernel

private theorem verify2992 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2992+t)) = true := by decide +kernel

private theorem verify3008 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3008+t)) = true := by decide +kernel

private theorem verify3024 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3024+t)) = true := by decide +kernel

private theorem verify3040 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3040+t)) = true := by decide +kernel

private theorem verify3056 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3056+t)) = true := by decide +kernel

theorem ids2816 (j : Nat) (lo : 2816 ≤ j) (hi : j < 3072) : identify (orbitBoard6 j) = j := by
  apply beq_iff_eq.mp
  by_cases h2816 : j < 2832
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2816 (by omega) (by omega)
  by_cases h2832 : j < 2848
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2832 (by omega) (by omega)
  by_cases h2848 : j < 2864
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2848 (by omega) (by omega)
  by_cases h2864 : j < 2880
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2864 (by omega) (by omega)
  by_cases h2880 : j < 2896
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2880 (by omega) (by omega)
  by_cases h2896 : j < 2912
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2896 (by omega) (by omega)
  by_cases h2912 : j < 2928
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2912 (by omega) (by omega)
  by_cases h2928 : j < 2944
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2928 (by omega) (by omega)
  by_cases h2944 : j < 2960
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2944 (by omega) (by omega)
  by_cases h2960 : j < 2976
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2960 (by omega) (by omega)
  by_cases h2976 : j < 2992
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2976 (by omega) (by omega)
  by_cases h2992 : j < 3008
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2992 (by omega) (by omega)
  by_cases h3008 : j < 3024
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3008 (by omega) (by omega)
  by_cases h3024 : j < 3040
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3024 (by omega) (by omega)
  by_cases h3040 : j < 3056
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3040 (by omega) (by omega)
  exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3056 (by omega) (by omega)

end RyserConjecture.Replay.OrbitInvariant
