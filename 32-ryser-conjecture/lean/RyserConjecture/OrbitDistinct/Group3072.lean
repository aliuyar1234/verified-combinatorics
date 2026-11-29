import RyserConjecture.OrbitDistinct.Data

namespace RyserConjecture.Replay.OrbitInvariant

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem verify3072 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3072+t)) = true := by decide +kernel

private theorem verify3088 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3088+t)) = true := by decide +kernel

private theorem verify3104 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3104+t)) = true := by decide +kernel

private theorem verify3120 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3120+t)) = true := by decide +kernel

private theorem verify3136 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3136+t)) = true := by decide +kernel

private theorem verify3152 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3152+t)) = true := by decide +kernel

private theorem verify3168 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3168+t)) = true := by decide +kernel

private theorem verify3184 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3184+t)) = true := by decide +kernel

private theorem verify3200 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3200+t)) = true := by decide +kernel

private theorem verify3216 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3216+t)) = true := by decide +kernel

private theorem verify3232 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3232+t)) = true := by decide +kernel

private theorem verify3248 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3248+t)) = true := by decide +kernel

private theorem verify3264 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3264+t)) = true := by decide +kernel

private theorem verify3280 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3280+t)) = true := by decide +kernel

private theorem verify3296 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3296+t)) = true := by decide +kernel

private theorem verify3312 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3312+t)) = true := by decide +kernel

theorem ids3072 (j : Nat) (lo : 3072 ≤ j) (hi : j < 3328) : identify (orbitBoard6 j) = j := by
  apply beq_iff_eq.mp
  by_cases h3072 : j < 3088
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3072 (by omega) (by omega)
  by_cases h3088 : j < 3104
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3088 (by omega) (by omega)
  by_cases h3104 : j < 3120
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3104 (by omega) (by omega)
  by_cases h3120 : j < 3136
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3120 (by omega) (by omega)
  by_cases h3136 : j < 3152
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3136 (by omega) (by omega)
  by_cases h3152 : j < 3168
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3152 (by omega) (by omega)
  by_cases h3168 : j < 3184
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3168 (by omega) (by omega)
  by_cases h3184 : j < 3200
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3184 (by omega) (by omega)
  by_cases h3200 : j < 3216
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3200 (by omega) (by omega)
  by_cases h3216 : j < 3232
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3216 (by omega) (by omega)
  by_cases h3232 : j < 3248
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3232 (by omega) (by omega)
  by_cases h3248 : j < 3264
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3248 (by omega) (by omega)
  by_cases h3264 : j < 3280
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3264 (by omega) (by omega)
  by_cases h3280 : j < 3296
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3280 (by omega) (by omega)
  by_cases h3296 : j < 3312
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3296 (by omega) (by omega)
  exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3312 (by omega) (by omega)

end RyserConjecture.Replay.OrbitInvariant
