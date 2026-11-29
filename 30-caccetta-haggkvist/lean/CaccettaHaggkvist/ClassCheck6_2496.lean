import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part2496 : scoreRows 2496 4 = true := by decide +kernel
private theorem part2500 : scoreRows 2500 4 = true := by decide +kernel
private theorem part2504 : scoreRows 2504 4 = true := by decide +kernel
private theorem part2508 : scoreRows 2508 4 = true := by decide +kernel
private theorem part2512 : scoreRows 2512 4 = true := by decide +kernel
private theorem part2516 : scoreRows 2516 4 = true := by decide +kernel
private theorem part2520 : scoreRows 2520 4 = true := by decide +kernel
private theorem part2524 : scoreRows 2524 4 = true := by decide +kernel
private theorem part2528 : scoreRows 2528 4 = true := by decide +kernel
private theorem part2532 : scoreRows 2532 4 = true := by decide +kernel
private theorem part2536 : scoreRows 2536 4 = true := by decide +kernel
private theorem part2540 : scoreRows 2540 4 = true := by decide +kernel
private theorem part2544 : scoreRows 2544 4 = true := by decide +kernel
private theorem part2548 : scoreRows 2548 4 = true := by decide +kernel
private theorem part2552 : scoreRows 2552 4 = true := by decide +kernel
private theorem part2556 : scoreRows 2556 4 = true := by decide +kernel
theorem negativeFrom2496 (i : Nat) (lo : 2496 ≤ i) (hi : i < 2560) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h2528 : i < 2528
  · by_cases h2512 : i < 2512
    · by_cases h2504 : i < 2504
      · by_cases h2500 : i < 2500
        · exact scoreRows_spec part2496 i (by omega) (by omega)
        · exact scoreRows_spec part2500 i (by omega) (by omega)
      · by_cases h2508 : i < 2508
        · exact scoreRows_spec part2504 i (by omega) (by omega)
        · exact scoreRows_spec part2508 i (by omega) (by omega)
    · by_cases h2520 : i < 2520
      · by_cases h2516 : i < 2516
        · exact scoreRows_spec part2512 i (by omega) (by omega)
        · exact scoreRows_spec part2516 i (by omega) (by omega)
      · by_cases h2524 : i < 2524
        · exact scoreRows_spec part2520 i (by omega) (by omega)
        · exact scoreRows_spec part2524 i (by omega) (by omega)
  · by_cases h2544 : i < 2544
    · by_cases h2536 : i < 2536
      · by_cases h2532 : i < 2532
        · exact scoreRows_spec part2528 i (by omega) (by omega)
        · exact scoreRows_spec part2532 i (by omega) (by omega)
      · by_cases h2540 : i < 2540
        · exact scoreRows_spec part2536 i (by omega) (by omega)
        · exact scoreRows_spec part2540 i (by omega) (by omega)
    · by_cases h2552 : i < 2552
      · by_cases h2548 : i < 2548
        · exact scoreRows_spec part2544 i (by omega) (by omega)
        · exact scoreRows_spec part2548 i (by omega) (by omega)
      · by_cases h2556 : i < 2556
        · exact scoreRows_spec part2552 i (by omega) (by omega)
        · exact scoreRows_spec part2556 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
