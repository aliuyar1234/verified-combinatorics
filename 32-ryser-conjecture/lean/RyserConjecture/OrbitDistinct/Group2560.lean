import RyserConjecture.OrbitDistinct.Data

namespace RyserConjecture.Replay.OrbitInvariant

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem verify2560 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2560+t)) = true := by decide +kernel

private theorem verify2576 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2576+t)) = true := by decide +kernel

private theorem verify2592 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2592+t)) = true := by decide +kernel

private theorem verify2608 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2608+t)) = true := by decide +kernel

private theorem verify2624 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2624+t)) = true := by decide +kernel

private theorem verify2640 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2640+t)) = true := by decide +kernel

private theorem verify2656 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2656+t)) = true := by decide +kernel

private theorem verify2672 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2672+t)) = true := by decide +kernel

private theorem verify2688 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2688+t)) = true := by decide +kernel

private theorem verify2704 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2704+t)) = true := by decide +kernel

private theorem verify2720 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2720+t)) = true := by decide +kernel

private theorem verify2736 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2736+t)) = true := by decide +kernel

private theorem verify2752 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2752+t)) = true := by decide +kernel

private theorem verify2768 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2768+t)) = true := by decide +kernel

private theorem verify2784 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2784+t)) = true := by decide +kernel

private theorem verify2800 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2800+t)) = true := by decide +kernel

theorem ids2560 (j : Nat) (lo : 2560 ≤ j) (hi : j < 2816) : identify (orbitBoard6 j) = j := by
  apply beq_iff_eq.mp
  by_cases h2560 : j < 2576
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2560 (by omega) (by omega)
  by_cases h2576 : j < 2592
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2576 (by omega) (by omega)
  by_cases h2592 : j < 2608
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2592 (by omega) (by omega)
  by_cases h2608 : j < 2624
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2608 (by omega) (by omega)
  by_cases h2624 : j < 2640
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2624 (by omega) (by omega)
  by_cases h2640 : j < 2656
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2640 (by omega) (by omega)
  by_cases h2656 : j < 2672
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2656 (by omega) (by omega)
  by_cases h2672 : j < 2688
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2672 (by omega) (by omega)
  by_cases h2688 : j < 2704
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2688 (by omega) (by omega)
  by_cases h2704 : j < 2720
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2704 (by omega) (by omega)
  by_cases h2720 : j < 2736
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2720 (by omega) (by omega)
  by_cases h2736 : j < 2752
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2736 (by omega) (by omega)
  by_cases h2752 : j < 2768
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2752 (by omega) (by omega)
  by_cases h2768 : j < 2784
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2768 (by omega) (by omega)
  by_cases h2784 : j < 2800
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2784 (by omega) (by omega)
  exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2800 (by omega) (by omega)

end RyserConjecture.Replay.OrbitInvariant
