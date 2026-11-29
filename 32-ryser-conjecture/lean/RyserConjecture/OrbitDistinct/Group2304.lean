import RyserConjecture.OrbitDistinct.Data

namespace RyserConjecture.Replay.OrbitInvariant

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem verify2304 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2304+t)) = true := by decide +kernel

private theorem verify2320 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2320+t)) = true := by decide +kernel

private theorem verify2336 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2336+t)) = true := by decide +kernel

private theorem verify2352 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2352+t)) = true := by decide +kernel

private theorem verify2368 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2368+t)) = true := by decide +kernel

private theorem verify2384 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2384+t)) = true := by decide +kernel

private theorem verify2400 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2400+t)) = true := by decide +kernel

private theorem verify2416 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2416+t)) = true := by decide +kernel

private theorem verify2432 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2432+t)) = true := by decide +kernel

private theorem verify2448 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2448+t)) = true := by decide +kernel

private theorem verify2464 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2464+t)) = true := by decide +kernel

private theorem verify2480 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2480+t)) = true := by decide +kernel

private theorem verify2496 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2496+t)) = true := by decide +kernel

private theorem verify2512 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2512+t)) = true := by decide +kernel

private theorem verify2528 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2528+t)) = true := by decide +kernel

private theorem verify2544 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2544+t)) = true := by decide +kernel

theorem ids2304 (j : Nat) (lo : 2304 ≤ j) (hi : j < 2560) : identify (orbitBoard6 j) = j := by
  apply beq_iff_eq.mp
  by_cases h2304 : j < 2320
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2304 (by omega) (by omega)
  by_cases h2320 : j < 2336
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2320 (by omega) (by omega)
  by_cases h2336 : j < 2352
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2336 (by omega) (by omega)
  by_cases h2352 : j < 2368
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2352 (by omega) (by omega)
  by_cases h2368 : j < 2384
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2368 (by omega) (by omega)
  by_cases h2384 : j < 2400
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2384 (by omega) (by omega)
  by_cases h2400 : j < 2416
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2400 (by omega) (by omega)
  by_cases h2416 : j < 2432
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2416 (by omega) (by omega)
  by_cases h2432 : j < 2448
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2432 (by omega) (by omega)
  by_cases h2448 : j < 2464
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2448 (by omega) (by omega)
  by_cases h2464 : j < 2480
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2464 (by omega) (by omega)
  by_cases h2480 : j < 2496
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2480 (by omega) (by omega)
  by_cases h2496 : j < 2512
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2496 (by omega) (by omega)
  by_cases h2512 : j < 2528
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2512 (by omega) (by omega)
  by_cases h2528 : j < 2544
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2528 (by omega) (by omega)
  exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2544 (by omega) (by omega)

end RyserConjecture.Replay.OrbitInvariant
