import RyserConjecture.OrbitDistinct.Data

namespace RyserConjecture.Replay.OrbitInvariant

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem verify3328 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3328+t)) = true := by decide +kernel

private theorem verify3344 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3344+t)) = true := by decide +kernel

private theorem verify3360 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3360+t)) = true := by decide +kernel

private theorem verify3376 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3376+t)) = true := by decide +kernel

private theorem verify3392 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3392+t)) = true := by decide +kernel

private theorem verify3408 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3408+t)) = true := by decide +kernel

private theorem verify3424 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3424+t)) = true := by decide +kernel

private theorem verify3440 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3440+t)) = true := by decide +kernel

private theorem verify3456 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3456+t)) = true := by decide +kernel

private theorem verify3472 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3472+t)) = true := by decide +kernel

private theorem verify3488 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3488+t)) = true := by decide +kernel

private theorem verify3504 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3504+t)) = true := by decide +kernel

private theorem verify3520 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3520+t)) = true := by decide +kernel

private theorem verify3536 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3536+t)) = true := by decide +kernel

private theorem verify3552 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3552+t)) = true := by decide +kernel

private theorem verify3568 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3568+t)) = true := by decide +kernel

theorem ids3328 (j : Nat) (lo : 3328 ≤ j) (hi : j < 3584) : identify (orbitBoard6 j) = j := by
  apply beq_iff_eq.mp
  by_cases h3328 : j < 3344
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3328 (by omega) (by omega)
  by_cases h3344 : j < 3360
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3344 (by omega) (by omega)
  by_cases h3360 : j < 3376
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3360 (by omega) (by omega)
  by_cases h3376 : j < 3392
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3376 (by omega) (by omega)
  by_cases h3392 : j < 3408
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3392 (by omega) (by omega)
  by_cases h3408 : j < 3424
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3408 (by omega) (by omega)
  by_cases h3424 : j < 3440
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3424 (by omega) (by omega)
  by_cases h3440 : j < 3456
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3440 (by omega) (by omega)
  by_cases h3456 : j < 3472
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3456 (by omega) (by omega)
  by_cases h3472 : j < 3488
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3472 (by omega) (by omega)
  by_cases h3488 : j < 3504
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3488 (by omega) (by omega)
  by_cases h3504 : j < 3520
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3504 (by omega) (by omega)
  by_cases h3520 : j < 3536
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3520 (by omega) (by omega)
  by_cases h3536 : j < 3552
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3536 (by omega) (by omega)
  by_cases h3552 : j < 3568
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3552 (by omega) (by omega)
  exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3568 (by omega) (by omega)

end RyserConjecture.Replay.OrbitInvariant
