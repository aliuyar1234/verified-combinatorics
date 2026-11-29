import RyserConjecture.OrbitDistinct.Data

namespace RyserConjecture.Replay.OrbitInvariant

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem verify3840 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3840+t)) = true := by decide +kernel

private theorem verify3856 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3856+t)) = true := by decide +kernel

private theorem verify3872 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3872+t)) = true := by decide +kernel

private theorem verify3888 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3888+t)) = true := by decide +kernel

private theorem verify3904 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3904+t)) = true := by decide +kernel

private theorem verify3920 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3920+t)) = true := by decide +kernel

private theorem verify3936 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3936+t)) = true := by decide +kernel

private theorem verify3952 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3952+t)) = true := by decide +kernel

private theorem verify3968 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3968+t)) = true := by decide +kernel

private theorem verify3984 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (3984+t)) = true := by decide +kernel

private theorem verify4000 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4000+t)) = true := by decide +kernel

private theorem verify4016 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4016+t)) = true := by decide +kernel

private theorem verify4032 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4032+t)) = true := by decide +kernel

private theorem verify4048 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4048+t)) = true := by decide +kernel

private theorem verify4064 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4064+t)) = true := by decide +kernel

private theorem verify4080 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (4080+t)) = true := by decide +kernel

theorem ids3840 (j : Nat) (lo : 3840 ≤ j) (hi : j < 4096) : identify (orbitBoard6 j) = j := by
  apply beq_iff_eq.mp
  by_cases h3840 : j < 3856
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3840 (by omega) (by omega)
  by_cases h3856 : j < 3872
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3856 (by omega) (by omega)
  by_cases h3872 : j < 3888
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3872 (by omega) (by omega)
  by_cases h3888 : j < 3904
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3888 (by omega) (by omega)
  by_cases h3904 : j < 3920
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3904 (by omega) (by omega)
  by_cases h3920 : j < 3936
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3920 (by omega) (by omega)
  by_cases h3936 : j < 3952
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3936 (by omega) (by omega)
  by_cases h3952 : j < 3968
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3952 (by omega) (by omega)
  by_cases h3968 : j < 3984
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3968 (by omega) (by omega)
  by_cases h3984 : j < 4000
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify3984 (by omega) (by omega)
  by_cases h4000 : j < 4016
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4000 (by omega) (by omega)
  by_cases h4016 : j < 4032
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4016 (by omega) (by omega)
  by_cases h4032 : j < 4048
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4032 (by omega) (by omega)
  by_cases h4048 : j < 4064
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4048 (by omega) (by omega)
  by_cases h4064 : j < 4080
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4064 (by omega) (by omega)
  exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify4080 (by omega) (by omega)

end RyserConjecture.Replay.OrbitInvariant
