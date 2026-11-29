import RyserConjecture.OrbitDistinct.Data

namespace RyserConjecture.Replay.OrbitInvariant

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem verify4096 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4096+t)) = true := by decide +kernel

private theorem verify4112 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4112+t)) = true := by decide +kernel

private theorem verify4128 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4128+t)) = true := by decide +kernel

private theorem verify4144 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4144+t)) = true := by decide +kernel

private theorem verify4160 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4160+t)) = true := by decide +kernel

private theorem verify4176 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4176+t)) = true := by decide +kernel

private theorem verify4192 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4192+t)) = true := by decide +kernel

private theorem verify4208 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4208+t)) = true := by decide +kernel

private theorem verify4224 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4224+t)) = true := by decide +kernel

private theorem verify4240 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4240+t)) = true := by decide +kernel

private theorem verify4256 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4256+t)) = true := by decide +kernel

private theorem verify4272 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4272+t)) = true := by decide +kernel

private theorem verify4288 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4288+t)) = true := by decide +kernel

private theorem verify4304 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4304+t)) = true := by decide +kernel

private theorem verify4320 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4320+t)) = true := by decide +kernel

private theorem verify4336 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4336+t)) = true := by decide +kernel

theorem ids4096 (j : Nat) (lo : 4096 ≤ j) (hi : j < 4352) : identify (orbitBoard6 j) = j := by
  apply beq_iff_eq.mp
  by_cases h4096 : j < 4112
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4096 (by omega) (by omega)
  by_cases h4112 : j < 4128
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4112 (by omega) (by omega)
  by_cases h4128 : j < 4144
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4128 (by omega) (by omega)
  by_cases h4144 : j < 4160
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4144 (by omega) (by omega)
  by_cases h4160 : j < 4176
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4160 (by omega) (by omega)
  by_cases h4176 : j < 4192
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4176 (by omega) (by omega)
  by_cases h4192 : j < 4208
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4192 (by omega) (by omega)
  by_cases h4208 : j < 4224
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4208 (by omega) (by omega)
  by_cases h4224 : j < 4240
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4224 (by omega) (by omega)
  by_cases h4240 : j < 4256
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4240 (by omega) (by omega)
  by_cases h4256 : j < 4272
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4256 (by omega) (by omega)
  by_cases h4272 : j < 4288
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4272 (by omega) (by omega)
  by_cases h4288 : j < 4304
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4288 (by omega) (by omega)
  by_cases h4304 : j < 4320
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4304 (by omega) (by omega)
  by_cases h4320 : j < 4336
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4320 (by omega) (by omega)
  exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4336 (by omega) (by omega)

end RyserConjecture.Replay.OrbitInvariant
