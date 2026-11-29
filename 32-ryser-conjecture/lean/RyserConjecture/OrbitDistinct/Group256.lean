import RyserConjecture.OrbitDistinct.Data

namespace RyserConjecture.Replay.OrbitInvariant

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem verify256 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (256+t)) = true := by decide +kernel

private theorem verify272 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (272+t)) = true := by decide +kernel

private theorem verify288 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (288+t)) = true := by decide +kernel

private theorem verify304 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (304+t)) = true := by decide +kernel

private theorem verify320 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (320+t)) = true := by decide +kernel

private theorem verify336 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (336+t)) = true := by decide +kernel

private theorem verify352 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (352+t)) = true := by decide +kernel

private theorem verify368 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (368+t)) = true := by decide +kernel

private theorem verify384 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (384+t)) = true := by decide +kernel

private theorem verify400 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (400+t)) = true := by decide +kernel

private theorem verify416 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (416+t)) = true := by decide +kernel

private theorem verify432 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (432+t)) = true := by decide +kernel

private theorem verify448 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (448+t)) = true := by decide +kernel

private theorem verify464 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (464+t)) = true := by decide +kernel

private theorem verify480 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (480+t)) = true := by decide +kernel

private theorem verify496 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (496+t)) = true := by decide +kernel

theorem ids256 (j : Nat) (lo : 256 ≤ j) (hi : j < 512) : identify (orbitBoard6 j) = j := by
  apply beq_iff_eq.mp
  by_cases h256 : j < 272
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify256 (by omega) (by omega)
  by_cases h272 : j < 288
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify272 (by omega) (by omega)
  by_cases h288 : j < 304
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify288 (by omega) (by omega)
  by_cases h304 : j < 320
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify304 (by omega) (by omega)
  by_cases h320 : j < 336
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify320 (by omega) (by omega)
  by_cases h336 : j < 352
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify336 (by omega) (by omega)
  by_cases h352 : j < 368
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify352 (by omega) (by omega)
  by_cases h368 : j < 384
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify368 (by omega) (by omega)
  by_cases h384 : j < 400
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify384 (by omega) (by omega)
  by_cases h400 : j < 416
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify400 (by omega) (by omega)
  by_cases h416 : j < 432
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify416 (by omega) (by omega)
  by_cases h432 : j < 448
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify432 (by omega) (by omega)
  by_cases h448 : j < 464
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify448 (by omega) (by omega)
  by_cases h464 : j < 480
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify464 (by omega) (by omega)
  by_cases h480 : j < 496
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify480 (by omega) (by omega)
  exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify496 (by omega) (by omega)

end RyserConjecture.Replay.OrbitInvariant
