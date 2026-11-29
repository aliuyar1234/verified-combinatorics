import RyserConjecture.OrbitDistinct.Data

namespace RyserConjecture.Replay.OrbitInvariant

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem verify512 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (512+t)) = true := by decide +kernel

private theorem verify528 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (528+t)) = true := by decide +kernel

private theorem verify544 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (544+t)) = true := by decide +kernel

private theorem verify560 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (560+t)) = true := by decide +kernel

private theorem verify576 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (576+t)) = true := by decide +kernel

private theorem verify592 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (592+t)) = true := by decide +kernel

private theorem verify608 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (608+t)) = true := by decide +kernel

private theorem verify624 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (624+t)) = true := by decide +kernel

private theorem verify640 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (640+t)) = true := by decide +kernel

private theorem verify656 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (656+t)) = true := by decide +kernel

private theorem verify672 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (672+t)) = true := by decide +kernel

private theorem verify688 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (688+t)) = true := by decide +kernel

private theorem verify704 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (704+t)) = true := by decide +kernel

private theorem verify720 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (720+t)) = true := by decide +kernel

private theorem verify736 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (736+t)) = true := by decide +kernel

private theorem verify752 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (752+t)) = true := by decide +kernel

theorem ids512 (j : Nat) (lo : 512 ≤ j) (hi : j < 768) : identify (orbitBoard6 j) = j := by
  apply beq_iff_eq.mp
  by_cases h512 : j < 528
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify512 (by omega) (by omega)
  by_cases h528 : j < 544
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify528 (by omega) (by omega)
  by_cases h544 : j < 560
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify544 (by omega) (by omega)
  by_cases h560 : j < 576
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify560 (by omega) (by omega)
  by_cases h576 : j < 592
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify576 (by omega) (by omega)
  by_cases h592 : j < 608
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify592 (by omega) (by omega)
  by_cases h608 : j < 624
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify608 (by omega) (by omega)
  by_cases h624 : j < 640
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify624 (by omega) (by omega)
  by_cases h640 : j < 656
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify640 (by omega) (by omega)
  by_cases h656 : j < 672
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify656 (by omega) (by omega)
  by_cases h672 : j < 688
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify672 (by omega) (by omega)
  by_cases h688 : j < 704
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify688 (by omega) (by omega)
  by_cases h704 : j < 720
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify704 (by omega) (by omega)
  by_cases h720 : j < 736
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify720 (by omega) (by omega)
  by_cases h736 : j < 752
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify736 (by omega) (by omega)
  exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify752 (by omega) (by omega)

end RyserConjecture.Replay.OrbitInvariant
