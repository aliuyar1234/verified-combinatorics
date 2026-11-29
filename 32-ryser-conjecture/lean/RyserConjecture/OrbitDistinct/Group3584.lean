import RyserConjecture.OrbitDistinct.Data

namespace RyserConjecture.Replay.OrbitInvariant

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem verify3584 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3584+t)) = true := by decide +kernel

private theorem verify3600 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3600+t)) = true := by decide +kernel

private theorem verify3616 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3616+t)) = true := by decide +kernel

private theorem verify3632 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3632+t)) = true := by decide +kernel

private theorem verify3648 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3648+t)) = true := by decide +kernel

private theorem verify3664 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3664+t)) = true := by decide +kernel

private theorem verify3680 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3680+t)) = true := by decide +kernel

private theorem verify3696 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3696+t)) = true := by decide +kernel

private theorem verify3712 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3712+t)) = true := by decide +kernel

private theorem verify3728 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3728+t)) = true := by decide +kernel

private theorem verify3744 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3744+t)) = true := by decide +kernel

private theorem verify3760 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3760+t)) = true := by decide +kernel

private theorem verify3776 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3776+t)) = true := by decide +kernel

private theorem verify3792 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3792+t)) = true := by decide +kernel

private theorem verify3808 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3808+t)) = true := by decide +kernel

private theorem verify3824 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3824+t)) = true := by decide +kernel

theorem ids3584 (j : Nat) (lo : 3584 ≤ j) (hi : j < 3840) : identify (orbitBoard6 j) = j := by
  apply beq_iff_eq.mp
  by_cases h3584 : j < 3600
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3584 (by omega) (by omega)
  by_cases h3600 : j < 3616
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3600 (by omega) (by omega)
  by_cases h3616 : j < 3632
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3616 (by omega) (by omega)
  by_cases h3632 : j < 3648
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3632 (by omega) (by omega)
  by_cases h3648 : j < 3664
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3648 (by omega) (by omega)
  by_cases h3664 : j < 3680
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3664 (by omega) (by omega)
  by_cases h3680 : j < 3696
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3680 (by omega) (by omega)
  by_cases h3696 : j < 3712
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3696 (by omega) (by omega)
  by_cases h3712 : j < 3728
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3712 (by omega) (by omega)
  by_cases h3728 : j < 3744
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3728 (by omega) (by omega)
  by_cases h3744 : j < 3760
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3744 (by omega) (by omega)
  by_cases h3760 : j < 3776
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3760 (by omega) (by omega)
  by_cases h3776 : j < 3792
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3776 (by omega) (by omega)
  by_cases h3792 : j < 3808
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3792 (by omega) (by omega)
  by_cases h3808 : j < 3824
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3808 (by omega) (by omega)
  exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3824 (by omega) (by omega)

end RyserConjecture.Replay.OrbitInvariant
