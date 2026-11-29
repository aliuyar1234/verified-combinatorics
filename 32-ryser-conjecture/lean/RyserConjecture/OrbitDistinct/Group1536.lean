import RyserConjecture.OrbitDistinct.Data

namespace RyserConjecture.Replay.OrbitInvariant

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem verify1536 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1536+t)) = true := by decide +kernel

private theorem verify1552 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1552+t)) = true := by decide +kernel

private theorem verify1568 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1568+t)) = true := by decide +kernel

private theorem verify1584 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1584+t)) = true := by decide +kernel

private theorem verify1600 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1600+t)) = true := by decide +kernel

private theorem verify1616 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1616+t)) = true := by decide +kernel

private theorem verify1632 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1632+t)) = true := by decide +kernel

private theorem verify1648 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1648+t)) = true := by decide +kernel

private theorem verify1664 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1664+t)) = true := by decide +kernel

private theorem verify1680 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1680+t)) = true := by decide +kernel

private theorem verify1696 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1696+t)) = true := by decide +kernel

private theorem verify1712 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1712+t)) = true := by decide +kernel

private theorem verify1728 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1728+t)) = true := by decide +kernel

private theorem verify1744 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1744+t)) = true := by decide +kernel

private theorem verify1760 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1760+t)) = true := by decide +kernel

private theorem verify1776 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1776+t)) = true := by decide +kernel

theorem ids1536 (j : Nat) (lo : 1536 ≤ j) (hi : j < 1792) : identify (orbitBoard6 j) = j := by
  apply beq_iff_eq.mp
  by_cases h1536 : j < 1552
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1536 (by omega) (by omega)
  by_cases h1552 : j < 1568
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1552 (by omega) (by omega)
  by_cases h1568 : j < 1584
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1568 (by omega) (by omega)
  by_cases h1584 : j < 1600
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1584 (by omega) (by omega)
  by_cases h1600 : j < 1616
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1600 (by omega) (by omega)
  by_cases h1616 : j < 1632
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1616 (by omega) (by omega)
  by_cases h1632 : j < 1648
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1632 (by omega) (by omega)
  by_cases h1648 : j < 1664
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1648 (by omega) (by omega)
  by_cases h1664 : j < 1680
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1664 (by omega) (by omega)
  by_cases h1680 : j < 1696
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1680 (by omega) (by omega)
  by_cases h1696 : j < 1712
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1696 (by omega) (by omega)
  by_cases h1712 : j < 1728
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1712 (by omega) (by omega)
  by_cases h1728 : j < 1744
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1728 (by omega) (by omega)
  by_cases h1744 : j < 1760
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1744 (by omega) (by omega)
  by_cases h1760 : j < 1776
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1760 (by omega) (by omega)
  exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1776 (by omega) (by omega)

end RyserConjecture.Replay.OrbitInvariant
