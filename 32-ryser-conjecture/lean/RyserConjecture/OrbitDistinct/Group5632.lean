import RyserConjecture.OrbitDistinct.Data

namespace RyserConjecture.Replay.OrbitInvariant

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem verify5632 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5632+t)) = true := by decide +kernel

private theorem verify5648 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5648+t)) = true := by decide +kernel

private theorem verify5664 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5664+t)) = true := by decide +kernel

private theorem verify5680 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5680+t)) = true := by decide +kernel

private theorem verify5696 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5696+t)) = true := by decide +kernel

private theorem verify5712 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5712+t)) = true := by decide +kernel

private theorem verify5728 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5728+t)) = true := by decide +kernel

private theorem verify5744 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5744+t)) = true := by decide +kernel

private theorem verify5760 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5760+t)) = true := by decide +kernel

private theorem verify5776 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5776+t)) = true := by decide +kernel

private theorem verify5792 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5792+t)) = true := by decide +kernel

private theorem verify5808 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5808+t)) = true := by decide +kernel

private theorem verify5824 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5824+t)) = true := by decide +kernel

private theorem verify5840 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5840+t)) = true := by decide +kernel

private theorem verify5856 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5856+t)) = true := by decide +kernel

private theorem verify5872 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (5872+t)) = true := by decide +kernel

theorem ids5632 (j : Nat) (lo : 5632 ≤ j) (hi : j < 5888) : identify (orbitBoard6 j) = j := by
  apply beq_iff_eq.mp
  by_cases h5632 : j < 5648
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5632 (by omega) (by omega)
  by_cases h5648 : j < 5664
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5648 (by omega) (by omega)
  by_cases h5664 : j < 5680
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5664 (by omega) (by omega)
  by_cases h5680 : j < 5696
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5680 (by omega) (by omega)
  by_cases h5696 : j < 5712
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5696 (by omega) (by omega)
  by_cases h5712 : j < 5728
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5712 (by omega) (by omega)
  by_cases h5728 : j < 5744
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5728 (by omega) (by omega)
  by_cases h5744 : j < 5760
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5744 (by omega) (by omega)
  by_cases h5760 : j < 5776
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5760 (by omega) (by omega)
  by_cases h5776 : j < 5792
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5776 (by omega) (by omega)
  by_cases h5792 : j < 5808
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5792 (by omega) (by omega)
  by_cases h5808 : j < 5824
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5808 (by omega) (by omega)
  by_cases h5824 : j < 5840
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5824 (by omega) (by omega)
  by_cases h5840 : j < 5856
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5840 (by omega) (by omega)
  by_cases h5856 : j < 5872
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5856 (by omega) (by omega)
  exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify5872 (by omega) (by omega)

end RyserConjecture.Replay.OrbitInvariant
