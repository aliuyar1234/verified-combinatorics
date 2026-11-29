import RyserConjecture.OrbitDistinct.Data

namespace RyserConjecture.Replay.OrbitInvariant

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem verify1024 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1024+t)) = true := by decide +kernel

private theorem verify1040 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1040+t)) = true := by decide +kernel

private theorem verify1056 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1056+t)) = true := by decide +kernel

private theorem verify1072 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1072+t)) = true := by decide +kernel

private theorem verify1088 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1088+t)) = true := by decide +kernel

private theorem verify1104 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1104+t)) = true := by decide +kernel

private theorem verify1120 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1120+t)) = true := by decide +kernel

private theorem verify1136 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1136+t)) = true := by decide +kernel

private theorem verify1152 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1152+t)) = true := by decide +kernel

private theorem verify1168 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1168+t)) = true := by decide +kernel

private theorem verify1184 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1184+t)) = true := by decide +kernel

private theorem verify1200 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1200+t)) = true := by decide +kernel

private theorem verify1216 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1216+t)) = true := by decide +kernel

private theorem verify1232 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1232+t)) = true := by decide +kernel

private theorem verify1248 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1248+t)) = true := by decide +kernel

private theorem verify1264 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1264+t)) = true := by decide +kernel

theorem ids1024 (j : Nat) (lo : 1024 ≤ j) (hi : j < 1280) : identify (orbitBoard6 j) = j := by
  apply beq_iff_eq.mp
  by_cases h1024 : j < 1040
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1024 (by omega) (by omega)
  by_cases h1040 : j < 1056
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1040 (by omega) (by omega)
  by_cases h1056 : j < 1072
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1056 (by omega) (by omega)
  by_cases h1072 : j < 1088
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1072 (by omega) (by omega)
  by_cases h1088 : j < 1104
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1088 (by omega) (by omega)
  by_cases h1104 : j < 1120
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1104 (by omega) (by omega)
  by_cases h1120 : j < 1136
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1120 (by omega) (by omega)
  by_cases h1136 : j < 1152
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1136 (by omega) (by omega)
  by_cases h1152 : j < 1168
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1152 (by omega) (by omega)
  by_cases h1168 : j < 1184
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1168 (by omega) (by omega)
  by_cases h1184 : j < 1200
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1184 (by omega) (by omega)
  by_cases h1200 : j < 1216
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1200 (by omega) (by omega)
  by_cases h1216 : j < 1232
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1216 (by omega) (by omega)
  by_cases h1232 : j < 1248
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1232 (by omega) (by omega)
  by_cases h1248 : j < 1264
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1248 (by omega) (by omega)
  exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1264 (by omega) (by omega)

end RyserConjecture.Replay.OrbitInvariant
