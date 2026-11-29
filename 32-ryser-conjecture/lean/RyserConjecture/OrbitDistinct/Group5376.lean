import RyserConjecture.OrbitDistinct.Data

namespace RyserConjecture.Replay.OrbitInvariant

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem verify5376 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5376+t)) = true := by decide +kernel

private theorem verify5392 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5392+t)) = true := by decide +kernel

private theorem verify5408 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5408+t)) = true := by decide +kernel

private theorem verify5424 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5424+t)) = true := by decide +kernel

private theorem verify5440 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5440+t)) = true := by decide +kernel

private theorem verify5456 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5456+t)) = true := by decide +kernel

private theorem verify5472 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5472+t)) = true := by decide +kernel

private theorem verify5488 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5488+t)) = true := by decide +kernel

private theorem verify5504 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5504+t)) = true := by decide +kernel

private theorem verify5520 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5520+t)) = true := by decide +kernel

private theorem verify5536 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5536+t)) = true := by decide +kernel

private theorem verify5552 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5552+t)) = true := by decide +kernel

private theorem verify5568 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5568+t)) = true := by decide +kernel

private theorem verify5584 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5584+t)) = true := by decide +kernel

private theorem verify5600 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5600+t)) = true := by decide +kernel

private theorem verify5616 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5616+t)) = true := by decide +kernel

theorem ids5376 (j : Nat) (lo : 5376 ≤ j) (hi : j < 5632) : identify (orbitBoard6 j) = j := by
  apply beq_iff_eq.mp
  by_cases h5376 : j < 5392
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5376 (by omega) (by omega)
  by_cases h5392 : j < 5408
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5392 (by omega) (by omega)
  by_cases h5408 : j < 5424
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5408 (by omega) (by omega)
  by_cases h5424 : j < 5440
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5424 (by omega) (by omega)
  by_cases h5440 : j < 5456
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5440 (by omega) (by omega)
  by_cases h5456 : j < 5472
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5456 (by omega) (by omega)
  by_cases h5472 : j < 5488
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5472 (by omega) (by omega)
  by_cases h5488 : j < 5504
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5488 (by omega) (by omega)
  by_cases h5504 : j < 5520
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5504 (by omega) (by omega)
  by_cases h5520 : j < 5536
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5520 (by omega) (by omega)
  by_cases h5536 : j < 5552
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5536 (by omega) (by omega)
  by_cases h5552 : j < 5568
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5552 (by omega) (by omega)
  by_cases h5568 : j < 5584
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5568 (by omega) (by omega)
  by_cases h5584 : j < 5600
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5584 (by omega) (by omega)
  by_cases h5600 : j < 5616
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5600 (by omega) (by omega)
  exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5616 (by omega) (by omega)

end RyserConjecture.Replay.OrbitInvariant
