import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part2432 : scoreRows 2432 4 = true := by decide +kernel
private theorem part2436 : scoreRows 2436 4 = true := by decide +kernel
private theorem part2440 : scoreRows 2440 4 = true := by decide +kernel
private theorem part2444 : scoreRows 2444 4 = true := by decide +kernel
private theorem part2448 : scoreRows 2448 4 = true := by decide +kernel
private theorem part2452 : scoreRows 2452 4 = true := by decide +kernel
private theorem part2456 : scoreRows 2456 4 = true := by decide +kernel
private theorem part2460 : scoreRows 2460 4 = true := by decide +kernel
private theorem part2464 : scoreRows 2464 4 = true := by decide +kernel
private theorem part2468 : scoreRows 2468 4 = true := by decide +kernel
private theorem part2472 : scoreRows 2472 4 = true := by decide +kernel
private theorem part2476 : scoreRows 2476 4 = true := by decide +kernel
private theorem part2480 : scoreRows 2480 4 = true := by decide +kernel
private theorem part2484 : scoreRows 2484 4 = true := by decide +kernel
private theorem part2488 : scoreRows 2488 4 = true := by decide +kernel
private theorem part2492 : scoreRows 2492 4 = true := by decide +kernel
theorem negativeFrom2432 (i : Nat) (lo : 2432 ≤ i) (hi : i < 2496) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h2464 : i < 2464
  · by_cases h2448 : i < 2448
    · by_cases h2440 : i < 2440
      · by_cases h2436 : i < 2436
        · exact scoreRows_spec part2432 i (by omega) (by omega)
        · exact scoreRows_spec part2436 i (by omega) (by omega)
      · by_cases h2444 : i < 2444
        · exact scoreRows_spec part2440 i (by omega) (by omega)
        · exact scoreRows_spec part2444 i (by omega) (by omega)
    · by_cases h2456 : i < 2456
      · by_cases h2452 : i < 2452
        · exact scoreRows_spec part2448 i (by omega) (by omega)
        · exact scoreRows_spec part2452 i (by omega) (by omega)
      · by_cases h2460 : i < 2460
        · exact scoreRows_spec part2456 i (by omega) (by omega)
        · exact scoreRows_spec part2460 i (by omega) (by omega)
  · by_cases h2480 : i < 2480
    · by_cases h2472 : i < 2472
      · by_cases h2468 : i < 2468
        · exact scoreRows_spec part2464 i (by omega) (by omega)
        · exact scoreRows_spec part2468 i (by omega) (by omega)
      · by_cases h2476 : i < 2476
        · exact scoreRows_spec part2472 i (by omega) (by omega)
        · exact scoreRows_spec part2476 i (by omega) (by omega)
    · by_cases h2488 : i < 2488
      · by_cases h2484 : i < 2484
        · exact scoreRows_spec part2480 i (by omega) (by omega)
        · exact scoreRows_spec part2484 i (by omega) (by omega)
      · by_cases h2492 : i < 2492
        · exact scoreRows_spec part2488 i (by omega) (by omega)
        · exact scoreRows_spec part2492 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
