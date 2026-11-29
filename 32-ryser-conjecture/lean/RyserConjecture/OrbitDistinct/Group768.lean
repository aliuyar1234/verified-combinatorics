import RyserConjecture.OrbitDistinct.Data

namespace RyserConjecture.Replay.OrbitInvariant

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem verify768 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (768+t)) = true := by decide +kernel

private theorem verify784 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (784+t)) = true := by decide +kernel

private theorem verify800 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (800+t)) = true := by decide +kernel

private theorem verify816 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (816+t)) = true := by decide +kernel

private theorem verify832 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (832+t)) = true := by decide +kernel

private theorem verify848 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (848+t)) = true := by decide +kernel

private theorem verify864 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (864+t)) = true := by decide +kernel

private theorem verify880 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (880+t)) = true := by decide +kernel

private theorem verify896 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (896+t)) = true := by decide +kernel

private theorem verify912 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (912+t)) = true := by decide +kernel

private theorem verify928 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (928+t)) = true := by decide +kernel

private theorem verify944 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (944+t)) = true := by decide +kernel

private theorem verify960 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (960+t)) = true := by decide +kernel

private theorem verify976 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (976+t)) = true := by decide +kernel

private theorem verify992 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (992+t)) = true := by decide +kernel

private theorem verify1008 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1008+t)) = true := by decide +kernel

theorem ids768 (j : Nat) (lo : 768 ≤ j) (hi : j < 1024) : identify (orbitBoard6 j) = j := by
  apply beq_iff_eq.mp
  by_cases h768 : j < 784
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify768 (by omega) (by omega)
  by_cases h784 : j < 800
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify784 (by omega) (by omega)
  by_cases h800 : j < 816
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify800 (by omega) (by omega)
  by_cases h816 : j < 832
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify816 (by omega) (by omega)
  by_cases h832 : j < 848
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify832 (by omega) (by omega)
  by_cases h848 : j < 864
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify848 (by omega) (by omega)
  by_cases h864 : j < 880
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify864 (by omega) (by omega)
  by_cases h880 : j < 896
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify880 (by omega) (by omega)
  by_cases h896 : j < 912
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify896 (by omega) (by omega)
  by_cases h912 : j < 928
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify912 (by omega) (by omega)
  by_cases h928 : j < 944
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify928 (by omega) (by omega)
  by_cases h944 : j < 960
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify944 (by omega) (by omega)
  by_cases h960 : j < 976
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify960 (by omega) (by omega)
  by_cases h976 : j < 992
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify976 (by omega) (by omega)
  by_cases h992 : j < 1008
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify992 (by omega) (by omega)
  exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1008 (by omega) (by omega)

end RyserConjecture.Replay.OrbitInvariant
