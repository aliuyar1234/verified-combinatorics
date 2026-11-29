import RyserConjecture.OrbitDistinct.Data

namespace RyserConjecture.Replay.OrbitInvariant

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem verify1280 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1280+t)) = true := by decide +kernel

private theorem verify1296 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1296+t)) = true := by decide +kernel

private theorem verify1312 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1312+t)) = true := by decide +kernel

private theorem verify1328 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1328+t)) = true := by decide +kernel

private theorem verify1344 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1344+t)) = true := by decide +kernel

private theorem verify1360 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1360+t)) = true := by decide +kernel

private theorem verify1376 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1376+t)) = true := by decide +kernel

private theorem verify1392 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1392+t)) = true := by decide +kernel

private theorem verify1408 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1408+t)) = true := by decide +kernel

private theorem verify1424 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1424+t)) = true := by decide +kernel

private theorem verify1440 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1440+t)) = true := by decide +kernel

private theorem verify1456 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1456+t)) = true := by decide +kernel

private theorem verify1472 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1472+t)) = true := by decide +kernel

private theorem verify1488 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1488+t)) = true := by decide +kernel

private theorem verify1504 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1504+t)) = true := by decide +kernel

private theorem verify1520 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1520+t)) = true := by decide +kernel

theorem ids1280 (j : Nat) (lo : 1280 ≤ j) (hi : j < 1536) : identify (orbitBoard6 j) = j := by
  apply beq_iff_eq.mp
  by_cases h1280 : j < 1296
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1280 (by omega) (by omega)
  by_cases h1296 : j < 1312
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1296 (by omega) (by omega)
  by_cases h1312 : j < 1328
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1312 (by omega) (by omega)
  by_cases h1328 : j < 1344
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1328 (by omega) (by omega)
  by_cases h1344 : j < 1360
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1344 (by omega) (by omega)
  by_cases h1360 : j < 1376
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1360 (by omega) (by omega)
  by_cases h1376 : j < 1392
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1376 (by omega) (by omega)
  by_cases h1392 : j < 1408
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1392 (by omega) (by omega)
  by_cases h1408 : j < 1424
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1408 (by omega) (by omega)
  by_cases h1424 : j < 1440
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1424 (by omega) (by omega)
  by_cases h1440 : j < 1456
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1440 (by omega) (by omega)
  by_cases h1456 : j < 1472
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1456 (by omega) (by omega)
  by_cases h1472 : j < 1488
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1472 (by omega) (by omega)
  by_cases h1488 : j < 1504
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1488 (by omega) (by omega)
  by_cases h1504 : j < 1520
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1504 (by omega) (by omega)
  exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1520 (by omega) (by omega)

end RyserConjecture.Replay.OrbitInvariant
