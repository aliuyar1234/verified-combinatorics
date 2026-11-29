import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part2048 : scoreRows 2048 4 = true := by decide +kernel
private theorem part2052 : scoreRows 2052 4 = true := by decide +kernel
private theorem part2056 : scoreRows 2056 4 = true := by decide +kernel
private theorem part2060 : scoreRows 2060 4 = true := by decide +kernel
private theorem part2064 : scoreRows 2064 4 = true := by decide +kernel
private theorem part2068 : scoreRows 2068 4 = true := by decide +kernel
private theorem part2072 : scoreRows 2072 4 = true := by decide +kernel
private theorem part2076 : scoreRows 2076 4 = true := by decide +kernel
private theorem part2080 : scoreRows 2080 4 = true := by decide +kernel
private theorem part2084 : scoreRows 2084 4 = true := by decide +kernel
private theorem part2088 : scoreRows 2088 4 = true := by decide +kernel
private theorem part2092 : scoreRows 2092 4 = true := by decide +kernel
private theorem part2096 : scoreRows 2096 4 = true := by decide +kernel
private theorem part2100 : scoreRows 2100 4 = true := by decide +kernel
private theorem part2104 : scoreRows 2104 4 = true := by decide +kernel
private theorem part2108 : scoreRows 2108 4 = true := by decide +kernel
theorem negativeFrom2048 (i : Nat) (lo : 2048 ≤ i) (hi : i < 2112) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h2080 : i < 2080
  · by_cases h2064 : i < 2064
    · by_cases h2056 : i < 2056
      · by_cases h2052 : i < 2052
        · exact scoreRows_spec part2048 i (by omega) (by omega)
        · exact scoreRows_spec part2052 i (by omega) (by omega)
      · by_cases h2060 : i < 2060
        · exact scoreRows_spec part2056 i (by omega) (by omega)
        · exact scoreRows_spec part2060 i (by omega) (by omega)
    · by_cases h2072 : i < 2072
      · by_cases h2068 : i < 2068
        · exact scoreRows_spec part2064 i (by omega) (by omega)
        · exact scoreRows_spec part2068 i (by omega) (by omega)
      · by_cases h2076 : i < 2076
        · exact scoreRows_spec part2072 i (by omega) (by omega)
        · exact scoreRows_spec part2076 i (by omega) (by omega)
  · by_cases h2096 : i < 2096
    · by_cases h2088 : i < 2088
      · by_cases h2084 : i < 2084
        · exact scoreRows_spec part2080 i (by omega) (by omega)
        · exact scoreRows_spec part2084 i (by omega) (by omega)
      · by_cases h2092 : i < 2092
        · exact scoreRows_spec part2088 i (by omega) (by omega)
        · exact scoreRows_spec part2092 i (by omega) (by omega)
    · by_cases h2104 : i < 2104
      · by_cases h2100 : i < 2100
        · exact scoreRows_spec part2096 i (by omega) (by omega)
        · exact scoreRows_spec part2100 i (by omega) (by omega)
      · by_cases h2108 : i < 2108
        · exact scoreRows_spec part2104 i (by omega) (by omega)
        · exact scoreRows_spec part2108 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
