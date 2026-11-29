import RyserConjecture.OrbitDistinct.Data

namespace RyserConjecture.Replay.OrbitInvariant

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem verify4864 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4864+t)) = true := by decide +kernel

private theorem verify4880 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4880+t)) = true := by decide +kernel

private theorem verify4896 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4896+t)) = true := by decide +kernel

private theorem verify4912 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4912+t)) = true := by decide +kernel

private theorem verify4928 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4928+t)) = true := by decide +kernel

private theorem verify4944 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4944+t)) = true := by decide +kernel

private theorem verify4960 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4960+t)) = true := by decide +kernel

private theorem verify4976 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4976+t)) = true := by decide +kernel

private theorem verify4992 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4992+t)) = true := by decide +kernel

private theorem verify5008 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5008+t)) = true := by decide +kernel

private theorem verify5024 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5024+t)) = true := by decide +kernel

private theorem verify5040 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5040+t)) = true := by decide +kernel

private theorem verify5056 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5056+t)) = true := by decide +kernel

private theorem verify5072 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5072+t)) = true := by decide +kernel

private theorem verify5088 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5088+t)) = true := by decide +kernel

private theorem verify5104 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5104+t)) = true := by decide +kernel

theorem ids4864 (j : Nat) (lo : 4864 ≤ j) (hi : j < 5120) : identify (orbitBoard6 j) = j := by
  apply beq_iff_eq.mp
  by_cases h4864 : j < 4880
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4864 (by omega) (by omega)
  by_cases h4880 : j < 4896
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4880 (by omega) (by omega)
  by_cases h4896 : j < 4912
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4896 (by omega) (by omega)
  by_cases h4912 : j < 4928
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4912 (by omega) (by omega)
  by_cases h4928 : j < 4944
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4928 (by omega) (by omega)
  by_cases h4944 : j < 4960
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4944 (by omega) (by omega)
  by_cases h4960 : j < 4976
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4960 (by omega) (by omega)
  by_cases h4976 : j < 4992
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4976 (by omega) (by omega)
  by_cases h4992 : j < 5008
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4992 (by omega) (by omega)
  by_cases h5008 : j < 5024
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5008 (by omega) (by omega)
  by_cases h5024 : j < 5040
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5024 (by omega) (by omega)
  by_cases h5040 : j < 5056
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5040 (by omega) (by omega)
  by_cases h5056 : j < 5072
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5056 (by omega) (by omega)
  by_cases h5072 : j < 5088
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5072 (by omega) (by omega)
  by_cases h5088 : j < 5104
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5088 (by omega) (by omega)
  exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5104 (by omega) (by omega)

end RyserConjecture.Replay.OrbitInvariant
