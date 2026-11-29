import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part2112 : scoreRows 2112 4 = true := by decide +kernel
private theorem part2116 : scoreRows 2116 4 = true := by decide +kernel
private theorem part2120 : scoreRows 2120 4 = true := by decide +kernel
private theorem part2124 : scoreRows 2124 4 = true := by decide +kernel
private theorem part2128 : scoreRows 2128 4 = true := by decide +kernel
private theorem part2132 : scoreRows 2132 4 = true := by decide +kernel
private theorem part2136 : scoreRows 2136 4 = true := by decide +kernel
private theorem part2140 : scoreRows 2140 4 = true := by decide +kernel
private theorem part2144 : scoreRows 2144 4 = true := by decide +kernel
private theorem part2148 : scoreRows 2148 4 = true := by decide +kernel
private theorem part2152 : scoreRows 2152 4 = true := by decide +kernel
private theorem part2156 : scoreRows 2156 4 = true := by decide +kernel
private theorem part2160 : scoreRows 2160 4 = true := by decide +kernel
private theorem part2164 : scoreRows 2164 4 = true := by decide +kernel
private theorem part2168 : scoreRows 2168 4 = true := by decide +kernel
private theorem part2172 : scoreRows 2172 4 = true := by decide +kernel
theorem negativeFrom2112 (i : Nat) (lo : 2112 ≤ i) (hi : i < 2176) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h2144 : i < 2144
  · by_cases h2128 : i < 2128
    · by_cases h2120 : i < 2120
      · by_cases h2116 : i < 2116
        · exact scoreRows_spec part2112 i (by omega) (by omega)
        · exact scoreRows_spec part2116 i (by omega) (by omega)
      · by_cases h2124 : i < 2124
        · exact scoreRows_spec part2120 i (by omega) (by omega)
        · exact scoreRows_spec part2124 i (by omega) (by omega)
    · by_cases h2136 : i < 2136
      · by_cases h2132 : i < 2132
        · exact scoreRows_spec part2128 i (by omega) (by omega)
        · exact scoreRows_spec part2132 i (by omega) (by omega)
      · by_cases h2140 : i < 2140
        · exact scoreRows_spec part2136 i (by omega) (by omega)
        · exact scoreRows_spec part2140 i (by omega) (by omega)
  · by_cases h2160 : i < 2160
    · by_cases h2152 : i < 2152
      · by_cases h2148 : i < 2148
        · exact scoreRows_spec part2144 i (by omega) (by omega)
        · exact scoreRows_spec part2148 i (by omega) (by omega)
      · by_cases h2156 : i < 2156
        · exact scoreRows_spec part2152 i (by omega) (by omega)
        · exact scoreRows_spec part2156 i (by omega) (by omega)
    · by_cases h2168 : i < 2168
      · by_cases h2164 : i < 2164
        · exact scoreRows_spec part2160 i (by omega) (by omega)
        · exact scoreRows_spec part2164 i (by omega) (by omega)
      · by_cases h2172 : i < 2172
        · exact scoreRows_spec part2168 i (by omega) (by omega)
        · exact scoreRows_spec part2172 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
