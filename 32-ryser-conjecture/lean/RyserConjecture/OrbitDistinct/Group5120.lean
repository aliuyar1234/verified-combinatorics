import RyserConjecture.OrbitDistinct.Data

namespace RyserConjecture.Replay.OrbitInvariant

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem verify5120 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5120+t)) = true := by decide +kernel

private theorem verify5136 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5136+t)) = true := by decide +kernel

private theorem verify5152 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5152+t)) = true := by decide +kernel

private theorem verify5168 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5168+t)) = true := by decide +kernel

private theorem verify5184 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5184+t)) = true := by decide +kernel

private theorem verify5200 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5200+t)) = true := by decide +kernel

private theorem verify5216 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5216+t)) = true := by decide +kernel

private theorem verify5232 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5232+t)) = true := by decide +kernel

private theorem verify5248 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5248+t)) = true := by decide +kernel

private theorem verify5264 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5264+t)) = true := by decide +kernel

private theorem verify5280 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5280+t)) = true := by decide +kernel

private theorem verify5296 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5296+t)) = true := by decide +kernel

private theorem verify5312 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5312+t)) = true := by decide +kernel

private theorem verify5328 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5328+t)) = true := by decide +kernel

private theorem verify5344 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5344+t)) = true := by decide +kernel

private theorem verify5360 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5360+t)) = true := by decide +kernel

theorem ids5120 (j : Nat) (lo : 5120 ≤ j) (hi : j < 5376) : identify (orbitBoard6 j) = j := by
  apply beq_iff_eq.mp
  by_cases h5120 : j < 5136
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5120 (by omega) (by omega)
  by_cases h5136 : j < 5152
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5136 (by omega) (by omega)
  by_cases h5152 : j < 5168
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5152 (by omega) (by omega)
  by_cases h5168 : j < 5184
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5168 (by omega) (by omega)
  by_cases h5184 : j < 5200
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5184 (by omega) (by omega)
  by_cases h5200 : j < 5216
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5200 (by omega) (by omega)
  by_cases h5216 : j < 5232
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5216 (by omega) (by omega)
  by_cases h5232 : j < 5248
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5232 (by omega) (by omega)
  by_cases h5248 : j < 5264
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5248 (by omega) (by omega)
  by_cases h5264 : j < 5280
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5264 (by omega) (by omega)
  by_cases h5280 : j < 5296
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5280 (by omega) (by omega)
  by_cases h5296 : j < 5312
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5296 (by omega) (by omega)
  by_cases h5312 : j < 5328
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5312 (by omega) (by omega)
  by_cases h5328 : j < 5344
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5328 (by omega) (by omega)
  by_cases h5344 : j < 5360
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5344 (by omega) (by omega)
  exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5360 (by omega) (by omega)

end RyserConjecture.Replay.OrbitInvariant
