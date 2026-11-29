import RyserConjecture.OrbitDistinct.Data

namespace RyserConjecture.Replay.OrbitInvariant

set_option maxHeartbeats 0

set_option maxRecDepth 100000

private theorem verify1792 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1792+t)) = true := by decide +kernel

private theorem verify1808 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1808+t)) = true := by decide +kernel

private theorem verify1824 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1824+t)) = true := by decide +kernel

private theorem verify1840 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1840+t)) = true := by decide +kernel

private theorem verify1856 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1856+t)) = true := by decide +kernel

private theorem verify1872 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1872+t)) = true := by decide +kernel

private theorem verify1888 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1888+t)) = true := by decide +kernel

private theorem verify1904 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1904+t)) = true := by decide +kernel

private theorem verify1920 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1920+t)) = true := by decide +kernel

private theorem verify1936 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1936+t)) = true := by decide +kernel

private theorem verify1952 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1952+t)) = true := by decide +kernel

private theorem verify1968 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1968+t)) = true := by decide +kernel

private theorem verify1984 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (1984+t)) = true := by decide +kernel

private theorem verify2000 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2000+t)) = true := by decide +kernel

private theorem verify2016 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2016+t)) = true := by decide +kernel

private theorem verify2032 : ((List.range 16).all fun t => (fun j => identify (orbitBoard6 j) == j) (2032+t)) = true := by decide +kernel

theorem ids1792 (j : Nat) (lo : 1792 ≤ j) (hi : j < 2048) : identify (orbitBoard6 j) = j := by
  apply beq_iff_eq.mp
  by_cases h1792 : j < 1808
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1792 (by omega) (by omega)
  by_cases h1808 : j < 1824
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1808 (by omega) (by omega)
  by_cases h1824 : j < 1840
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1824 (by omega) (by omega)
  by_cases h1840 : j < 1856
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1840 (by omega) (by omega)
  by_cases h1856 : j < 1872
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1856 (by omega) (by omega)
  by_cases h1872 : j < 1888
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1872 (by omega) (by omega)
  by_cases h1888 : j < 1904
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1888 (by omega) (by omega)
  by_cases h1904 : j < 1920
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1904 (by omega) (by omega)
  by_cases h1920 : j < 1936
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1920 (by omega) (by omega)
  by_cases h1936 : j < 1952
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1936 (by omega) (by omega)
  by_cases h1952 : j < 1968
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1952 (by omega) (by omega)
  by_cases h1968 : j < 1984
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1968 (by omega) (by omega)
  by_cases h1984 : j < 2000
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify1984 (by omega) (by omega)
  by_cases h2000 : j < 2016
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2000 (by omega) (by omega)
  by_cases h2016 : j < 2032
  · exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2016 (by omega) (by omega)
  exact orbitInterval (p := (fun j => identify (orbitBoard6 j) == j)) verify2032 (by omega) (by omega)

end RyserConjecture.Replay.OrbitInvariant
