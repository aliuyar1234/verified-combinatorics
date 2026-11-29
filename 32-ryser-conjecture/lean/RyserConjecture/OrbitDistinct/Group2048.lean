import RyserConjecture.OrbitDistinct.Data

namespace RyserConjecture.Replay.OrbitInvariant

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem verify2048 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2048+t)) = true := by decide +kernel

private theorem verify2064 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2064+t)) = true := by decide +kernel

private theorem verify2080 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2080+t)) = true := by decide +kernel

private theorem verify2096 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2096+t)) = true := by decide +kernel

private theorem verify2112 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2112+t)) = true := by decide +kernel

private theorem verify2128 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2128+t)) = true := by decide +kernel

private theorem verify2144 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2144+t)) = true := by decide +kernel

private theorem verify2160 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2160+t)) = true := by decide +kernel

private theorem verify2176 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2176+t)) = true := by decide +kernel

private theorem verify2192 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2192+t)) = true := by decide +kernel

private theorem verify2208 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2208+t)) = true := by decide +kernel

private theorem verify2224 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2224+t)) = true := by decide +kernel

private theorem verify2240 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2240+t)) = true := by decide +kernel

private theorem verify2256 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2256+t)) = true := by decide +kernel

private theorem verify2272 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2272+t)) = true := by decide +kernel

private theorem verify2288 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2288+t)) = true := by decide +kernel

theorem ids2048 (j : Nat) (lo : 2048 ≤ j) (hi : j < 2304) : identify (orbitBoard6 j) = j := by
  apply beq_iff_eq.mp
  by_cases h2048 : j < 2064
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2048 (by omega) (by omega)
  by_cases h2064 : j < 2080
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2064 (by omega) (by omega)
  by_cases h2080 : j < 2096
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2080 (by omega) (by omega)
  by_cases h2096 : j < 2112
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2096 (by omega) (by omega)
  by_cases h2112 : j < 2128
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2112 (by omega) (by omega)
  by_cases h2128 : j < 2144
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2128 (by omega) (by omega)
  by_cases h2144 : j < 2160
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2144 (by omega) (by omega)
  by_cases h2160 : j < 2176
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2160 (by omega) (by omega)
  by_cases h2176 : j < 2192
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2176 (by omega) (by omega)
  by_cases h2192 : j < 2208
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2192 (by omega) (by omega)
  by_cases h2208 : j < 2224
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2208 (by omega) (by omega)
  by_cases h2224 : j < 2240
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2224 (by omega) (by omega)
  by_cases h2240 : j < 2256
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2240 (by omega) (by omega)
  by_cases h2256 : j < 2272
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2256 (by omega) (by omega)
  by_cases h2272 : j < 2288
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2272 (by omega) (by omega)
  exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2288 (by omega) (by omega)

end RyserConjecture.Replay.OrbitInvariant
