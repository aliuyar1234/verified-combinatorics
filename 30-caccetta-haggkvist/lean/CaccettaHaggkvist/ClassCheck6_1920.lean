import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part1920 : scoreRows 1920 4 = true := by decide +kernel
private theorem part1924 : scoreRows 1924 4 = true := by decide +kernel
private theorem part1928 : scoreRows 1928 4 = true := by decide +kernel
private theorem part1932 : scoreRows 1932 4 = true := by decide +kernel
private theorem part1936 : scoreRows 1936 4 = true := by decide +kernel
private theorem part1940 : scoreRows 1940 4 = true := by decide +kernel
private theorem part1944 : scoreRows 1944 4 = true := by decide +kernel
private theorem part1948 : scoreRows 1948 4 = true := by decide +kernel
private theorem part1952 : scoreRows 1952 4 = true := by decide +kernel
private theorem part1956 : scoreRows 1956 4 = true := by decide +kernel
private theorem part1960 : scoreRows 1960 4 = true := by decide +kernel
private theorem part1964 : scoreRows 1964 4 = true := by decide +kernel
private theorem part1968 : scoreRows 1968 4 = true := by decide +kernel
private theorem part1972 : scoreRows 1972 4 = true := by decide +kernel
private theorem part1976 : scoreRows 1976 4 = true := by decide +kernel
private theorem part1980 : scoreRows 1980 4 = true := by decide +kernel
theorem negativeFrom1920 (i : Nat) (lo : 1920 ≤ i) (hi : i < 1984) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h1952 : i < 1952
  · by_cases h1936 : i < 1936
    · by_cases h1928 : i < 1928
      · by_cases h1924 : i < 1924
        · exact scoreRows_spec part1920 i (by omega) (by omega)
        · exact scoreRows_spec part1924 i (by omega) (by omega)
      · by_cases h1932 : i < 1932
        · exact scoreRows_spec part1928 i (by omega) (by omega)
        · exact scoreRows_spec part1932 i (by omega) (by omega)
    · by_cases h1944 : i < 1944
      · by_cases h1940 : i < 1940
        · exact scoreRows_spec part1936 i (by omega) (by omega)
        · exact scoreRows_spec part1940 i (by omega) (by omega)
      · by_cases h1948 : i < 1948
        · exact scoreRows_spec part1944 i (by omega) (by omega)
        · exact scoreRows_spec part1948 i (by omega) (by omega)
  · by_cases h1968 : i < 1968
    · by_cases h1960 : i < 1960
      · by_cases h1956 : i < 1956
        · exact scoreRows_spec part1952 i (by omega) (by omega)
        · exact scoreRows_spec part1956 i (by omega) (by omega)
      · by_cases h1964 : i < 1964
        · exact scoreRows_spec part1960 i (by omega) (by omega)
        · exact scoreRows_spec part1964 i (by omega) (by omega)
    · by_cases h1976 : i < 1976
      · by_cases h1972 : i < 1972
        · exact scoreRows_spec part1968 i (by omega) (by omega)
        · exact scoreRows_spec part1972 i (by omega) (by omega)
      · by_cases h1980 : i < 1980
        · exact scoreRows_spec part1976 i (by omega) (by omega)
        · exact scoreRows_spec part1980 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
