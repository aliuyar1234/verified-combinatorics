import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part2240 : scoreRows 2240 4 = true := by decide +kernel
private theorem part2244 : scoreRows 2244 4 = true := by decide +kernel
private theorem part2248 : scoreRows 2248 4 = true := by decide +kernel
private theorem part2252 : scoreRows 2252 4 = true := by decide +kernel
private theorem part2256 : scoreRows 2256 4 = true := by decide +kernel
private theorem part2260 : scoreRows 2260 4 = true := by decide +kernel
private theorem part2264 : scoreRows 2264 4 = true := by decide +kernel
private theorem part2268 : scoreRows 2268 4 = true := by decide +kernel
private theorem part2272 : scoreRows 2272 4 = true := by decide +kernel
private theorem part2276 : scoreRows 2276 4 = true := by decide +kernel
private theorem part2280 : scoreRows 2280 4 = true := by decide +kernel
private theorem part2284 : scoreRows 2284 4 = true := by decide +kernel
private theorem part2288 : scoreRows 2288 4 = true := by decide +kernel
private theorem part2292 : scoreRows 2292 4 = true := by decide +kernel
private theorem part2296 : scoreRows 2296 4 = true := by decide +kernel
private theorem part2300 : scoreRows 2300 4 = true := by decide +kernel
theorem negativeFrom2240 (i : Nat) (lo : 2240 ≤ i) (hi : i < 2304) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h2272 : i < 2272
  · by_cases h2256 : i < 2256
    · by_cases h2248 : i < 2248
      · by_cases h2244 : i < 2244
        · exact scoreRows_spec part2240 i (by omega) (by omega)
        · exact scoreRows_spec part2244 i (by omega) (by omega)
      · by_cases h2252 : i < 2252
        · exact scoreRows_spec part2248 i (by omega) (by omega)
        · exact scoreRows_spec part2252 i (by omega) (by omega)
    · by_cases h2264 : i < 2264
      · by_cases h2260 : i < 2260
        · exact scoreRows_spec part2256 i (by omega) (by omega)
        · exact scoreRows_spec part2260 i (by omega) (by omega)
      · by_cases h2268 : i < 2268
        · exact scoreRows_spec part2264 i (by omega) (by omega)
        · exact scoreRows_spec part2268 i (by omega) (by omega)
  · by_cases h2288 : i < 2288
    · by_cases h2280 : i < 2280
      · by_cases h2276 : i < 2276
        · exact scoreRows_spec part2272 i (by omega) (by omega)
        · exact scoreRows_spec part2276 i (by omega) (by omega)
      · by_cases h2284 : i < 2284
        · exact scoreRows_spec part2280 i (by omega) (by omega)
        · exact scoreRows_spec part2284 i (by omega) (by omega)
    · by_cases h2296 : i < 2296
      · by_cases h2292 : i < 2292
        · exact scoreRows_spec part2288 i (by omega) (by omega)
        · exact scoreRows_spec part2292 i (by omega) (by omega)
      · by_cases h2300 : i < 2300
        · exact scoreRows_spec part2296 i (by omega) (by omega)
        · exact scoreRows_spec part2300 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
