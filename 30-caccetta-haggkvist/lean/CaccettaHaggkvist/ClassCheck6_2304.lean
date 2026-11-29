import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part2304 : scoreRows 2304 4 = true := by decide +kernel
private theorem part2308 : scoreRows 2308 4 = true := by decide +kernel
private theorem part2312 : scoreRows 2312 4 = true := by decide +kernel
private theorem part2316 : scoreRows 2316 4 = true := by decide +kernel
private theorem part2320 : scoreRows 2320 4 = true := by decide +kernel
private theorem part2324 : scoreRows 2324 4 = true := by decide +kernel
private theorem part2328 : scoreRows 2328 4 = true := by decide +kernel
private theorem part2332 : scoreRows 2332 4 = true := by decide +kernel
private theorem part2336 : scoreRows 2336 4 = true := by decide +kernel
private theorem part2340 : scoreRows 2340 4 = true := by decide +kernel
private theorem part2344 : scoreRows 2344 4 = true := by decide +kernel
private theorem part2348 : scoreRows 2348 4 = true := by decide +kernel
private theorem part2352 : scoreRows 2352 4 = true := by decide +kernel
private theorem part2356 : scoreRows 2356 4 = true := by decide +kernel
private theorem part2360 : scoreRows 2360 4 = true := by decide +kernel
private theorem part2364 : scoreRows 2364 4 = true := by decide +kernel
theorem negativeFrom2304 (i : Nat) (lo : 2304 ≤ i) (hi : i < 2368) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h2336 : i < 2336
  · by_cases h2320 : i < 2320
    · by_cases h2312 : i < 2312
      · by_cases h2308 : i < 2308
        · exact scoreRows_spec part2304 i (by omega) (by omega)
        · exact scoreRows_spec part2308 i (by omega) (by omega)
      · by_cases h2316 : i < 2316
        · exact scoreRows_spec part2312 i (by omega) (by omega)
        · exact scoreRows_spec part2316 i (by omega) (by omega)
    · by_cases h2328 : i < 2328
      · by_cases h2324 : i < 2324
        · exact scoreRows_spec part2320 i (by omega) (by omega)
        · exact scoreRows_spec part2324 i (by omega) (by omega)
      · by_cases h2332 : i < 2332
        · exact scoreRows_spec part2328 i (by omega) (by omega)
        · exact scoreRows_spec part2332 i (by omega) (by omega)
  · by_cases h2352 : i < 2352
    · by_cases h2344 : i < 2344
      · by_cases h2340 : i < 2340
        · exact scoreRows_spec part2336 i (by omega) (by omega)
        · exact scoreRows_spec part2340 i (by omega) (by omega)
      · by_cases h2348 : i < 2348
        · exact scoreRows_spec part2344 i (by omega) (by omega)
        · exact scoreRows_spec part2348 i (by omega) (by omega)
    · by_cases h2360 : i < 2360
      · by_cases h2356 : i < 2356
        · exact scoreRows_spec part2352 i (by omega) (by omega)
        · exact scoreRows_spec part2356 i (by omega) (by omega)
      · by_cases h2364 : i < 2364
        · exact scoreRows_spec part2360 i (by omega) (by omega)
        · exact scoreRows_spec part2364 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
