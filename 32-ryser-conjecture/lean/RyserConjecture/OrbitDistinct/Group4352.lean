import RyserConjecture.OrbitDistinct.Data

namespace RyserConjecture.Replay.OrbitInvariant

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem verify4352 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4352+t)) = true := by decide +kernel

private theorem verify4368 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4368+t)) = true := by decide +kernel

private theorem verify4384 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4384+t)) = true := by decide +kernel

private theorem verify4400 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4400+t)) = true := by decide +kernel

private theorem verify4416 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4416+t)) = true := by decide +kernel

private theorem verify4432 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4432+t)) = true := by decide +kernel

private theorem verify4448 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4448+t)) = true := by decide +kernel

private theorem verify4464 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4464+t)) = true := by decide +kernel

private theorem verify4480 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4480+t)) = true := by decide +kernel

private theorem verify4496 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4496+t)) = true := by decide +kernel

private theorem verify4512 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4512+t)) = true := by decide +kernel

private theorem verify4528 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4528+t)) = true := by decide +kernel

private theorem verify4544 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4544+t)) = true := by decide +kernel

private theorem verify4560 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4560+t)) = true := by decide +kernel

private theorem verify4576 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4576+t)) = true := by decide +kernel

private theorem verify4592 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4592+t)) = true := by decide +kernel

theorem ids4352 (j : Nat) (lo : 4352 ≤ j) (hi : j < 4608) : identify (orbitBoard6 j) = j := by
  apply beq_iff_eq.mp
  by_cases h4352 : j < 4368
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4352 (by omega) (by omega)
  by_cases h4368 : j < 4384
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4368 (by omega) (by omega)
  by_cases h4384 : j < 4400
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4384 (by omega) (by omega)
  by_cases h4400 : j < 4416
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4400 (by omega) (by omega)
  by_cases h4416 : j < 4432
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4416 (by omega) (by omega)
  by_cases h4432 : j < 4448
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4432 (by omega) (by omega)
  by_cases h4448 : j < 4464
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4448 (by omega) (by omega)
  by_cases h4464 : j < 4480
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4464 (by omega) (by omega)
  by_cases h4480 : j < 4496
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4480 (by omega) (by omega)
  by_cases h4496 : j < 4512
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4496 (by omega) (by omega)
  by_cases h4512 : j < 4528
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4512 (by omega) (by omega)
  by_cases h4528 : j < 4544
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4528 (by omega) (by omega)
  by_cases h4544 : j < 4560
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4544 (by omega) (by omega)
  by_cases h4560 : j < 4576
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4560 (by omega) (by omega)
  by_cases h4576 : j < 4592
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4576 (by omega) (by omega)
  exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4592 (by omega) (by omega)

end RyserConjecture.Replay.OrbitInvariant
