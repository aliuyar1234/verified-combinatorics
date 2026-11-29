import RyserConjecture.OrbitDistinct.Data

namespace RyserConjecture.Replay.OrbitInvariant

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem verify4608 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4608+t)) = true := by decide +kernel

private theorem verify4624 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4624+t)) = true := by decide +kernel

private theorem verify4640 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4640+t)) = true := by decide +kernel

private theorem verify4656 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4656+t)) = true := by decide +kernel

private theorem verify4672 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4672+t)) = true := by decide +kernel

private theorem verify4688 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4688+t)) = true := by decide +kernel

private theorem verify4704 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4704+t)) = true := by decide +kernel

private theorem verify4720 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4720+t)) = true := by decide +kernel

private theorem verify4736 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4736+t)) = true := by decide +kernel

private theorem verify4752 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4752+t)) = true := by decide +kernel

private theorem verify4768 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4768+t)) = true := by decide +kernel

private theorem verify4784 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4784+t)) = true := by decide +kernel

private theorem verify4800 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4800+t)) = true := by decide +kernel

private theorem verify4816 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4816+t)) = true := by decide +kernel

private theorem verify4832 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4832+t)) = true := by decide +kernel

private theorem verify4848 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4848+t)) = true := by decide +kernel

theorem ids4608 (j : Nat) (lo : 4608 ≤ j) (hi : j < 4864) : identify (orbitBoard6 j) = j := by
  apply beq_iff_eq.mp
  by_cases h4608 : j < 4624
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4608 (by omega) (by omega)
  by_cases h4624 : j < 4640
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4624 (by omega) (by omega)
  by_cases h4640 : j < 4656
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4640 (by omega) (by omega)
  by_cases h4656 : j < 4672
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4656 (by omega) (by omega)
  by_cases h4672 : j < 4688
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4672 (by omega) (by omega)
  by_cases h4688 : j < 4704
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4688 (by omega) (by omega)
  by_cases h4704 : j < 4720
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4704 (by omega) (by omega)
  by_cases h4720 : j < 4736
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4720 (by omega) (by omega)
  by_cases h4736 : j < 4752
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4736 (by omega) (by omega)
  by_cases h4752 : j < 4768
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4752 (by omega) (by omega)
  by_cases h4768 : j < 4784
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4768 (by omega) (by omega)
  by_cases h4784 : j < 4800
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4784 (by omega) (by omega)
  by_cases h4800 : j < 4816
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4800 (by omega) (by omega)
  by_cases h4816 : j < 4832
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4816 (by omega) (by omega)
  by_cases h4832 : j < 4848
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4832 (by omega) (by omega)
  exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4848 (by omega) (by omega)

end RyserConjecture.Replay.OrbitInvariant
