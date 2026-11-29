import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part2176 : scoreRows 2176 4 = true := by decide +kernel
private theorem part2180 : scoreRows 2180 4 = true := by decide +kernel
private theorem part2184 : scoreRows 2184 4 = true := by decide +kernel
private theorem part2188 : scoreRows 2188 4 = true := by decide +kernel
private theorem part2192 : scoreRows 2192 4 = true := by decide +kernel
private theorem part2196 : scoreRows 2196 4 = true := by decide +kernel
private theorem part2200 : scoreRows 2200 4 = true := by decide +kernel
private theorem part2204 : scoreRows 2204 4 = true := by decide +kernel
private theorem part2208 : scoreRows 2208 4 = true := by decide +kernel
private theorem part2212 : scoreRows 2212 4 = true := by decide +kernel
private theorem part2216 : scoreRows 2216 4 = true := by decide +kernel
private theorem part2220 : scoreRows 2220 4 = true := by decide +kernel
private theorem part2224 : scoreRows 2224 4 = true := by decide +kernel
private theorem part2228 : scoreRows 2228 4 = true := by decide +kernel
private theorem part2232 : scoreRows 2232 4 = true := by decide +kernel
private theorem part2236 : scoreRows 2236 4 = true := by decide +kernel
theorem negativeFrom2176 (i : Nat) (lo : 2176 ≤ i) (hi : i < 2240) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h2208 : i < 2208
  · by_cases h2192 : i < 2192
    · by_cases h2184 : i < 2184
      · by_cases h2180 : i < 2180
        · exact scoreRows_spec part2176 i (by omega) (by omega)
        · exact scoreRows_spec part2180 i (by omega) (by omega)
      · by_cases h2188 : i < 2188
        · exact scoreRows_spec part2184 i (by omega) (by omega)
        · exact scoreRows_spec part2188 i (by omega) (by omega)
    · by_cases h2200 : i < 2200
      · by_cases h2196 : i < 2196
        · exact scoreRows_spec part2192 i (by omega) (by omega)
        · exact scoreRows_spec part2196 i (by omega) (by omega)
      · by_cases h2204 : i < 2204
        · exact scoreRows_spec part2200 i (by omega) (by omega)
        · exact scoreRows_spec part2204 i (by omega) (by omega)
  · by_cases h2224 : i < 2224
    · by_cases h2216 : i < 2216
      · by_cases h2212 : i < 2212
        · exact scoreRows_spec part2208 i (by omega) (by omega)
        · exact scoreRows_spec part2212 i (by omega) (by omega)
      · by_cases h2220 : i < 2220
        · exact scoreRows_spec part2216 i (by omega) (by omega)
        · exact scoreRows_spec part2220 i (by omega) (by omega)
    · by_cases h2232 : i < 2232
      · by_cases h2228 : i < 2228
        · exact scoreRows_spec part2224 i (by omega) (by omega)
        · exact scoreRows_spec part2228 i (by omega) (by omega)
      · by_cases h2236 : i < 2236
        · exact scoreRows_spec part2232 i (by omega) (by omega)
        · exact scoreRows_spec part2236 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
