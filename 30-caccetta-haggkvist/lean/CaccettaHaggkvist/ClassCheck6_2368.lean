import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part2368 : scoreRows 2368 4 = true := by decide +kernel
private theorem part2372 : scoreRows 2372 4 = true := by decide +kernel
private theorem part2376 : scoreRows 2376 4 = true := by decide +kernel
private theorem part2380 : scoreRows 2380 4 = true := by decide +kernel
private theorem part2384 : scoreRows 2384 4 = true := by decide +kernel
private theorem part2388 : scoreRows 2388 4 = true := by decide +kernel
private theorem part2392 : scoreRows 2392 4 = true := by decide +kernel
private theorem part2396 : scoreRows 2396 4 = true := by decide +kernel
private theorem part2400 : scoreRows 2400 4 = true := by decide +kernel
private theorem part2404 : scoreRows 2404 4 = true := by decide +kernel
private theorem part2408 : scoreRows 2408 4 = true := by decide +kernel
private theorem part2412 : scoreRows 2412 4 = true := by decide +kernel
private theorem part2416 : scoreRows 2416 4 = true := by decide +kernel
private theorem part2420 : scoreRows 2420 4 = true := by decide +kernel
private theorem part2424 : scoreRows 2424 4 = true := by decide +kernel
private theorem part2428 : scoreRows 2428 4 = true := by decide +kernel
theorem negativeFrom2368 (i : Nat) (lo : 2368 ≤ i) (hi : i < 2432) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h2400 : i < 2400
  · by_cases h2384 : i < 2384
    · by_cases h2376 : i < 2376
      · by_cases h2372 : i < 2372
        · exact scoreRows_spec part2368 i (by omega) (by omega)
        · exact scoreRows_spec part2372 i (by omega) (by omega)
      · by_cases h2380 : i < 2380
        · exact scoreRows_spec part2376 i (by omega) (by omega)
        · exact scoreRows_spec part2380 i (by omega) (by omega)
    · by_cases h2392 : i < 2392
      · by_cases h2388 : i < 2388
        · exact scoreRows_spec part2384 i (by omega) (by omega)
        · exact scoreRows_spec part2388 i (by omega) (by omega)
      · by_cases h2396 : i < 2396
        · exact scoreRows_spec part2392 i (by omega) (by omega)
        · exact scoreRows_spec part2396 i (by omega) (by omega)
  · by_cases h2416 : i < 2416
    · by_cases h2408 : i < 2408
      · by_cases h2404 : i < 2404
        · exact scoreRows_spec part2400 i (by omega) (by omega)
        · exact scoreRows_spec part2404 i (by omega) (by omega)
      · by_cases h2412 : i < 2412
        · exact scoreRows_spec part2408 i (by omega) (by omega)
        · exact scoreRows_spec part2412 i (by omega) (by omega)
    · by_cases h2424 : i < 2424
      · by_cases h2420 : i < 2420
        · exact scoreRows_spec part2416 i (by omega) (by omega)
        · exact scoreRows_spec part2420 i (by omega) (by omega)
      · by_cases h2428 : i < 2428
        · exact scoreRows_spec part2424 i (by omega) (by omega)
        · exact scoreRows_spec part2428 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
