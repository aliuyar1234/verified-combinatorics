import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part2560 : scoreRows 2560 4 = true := by decide +kernel
private theorem part2564 : scoreRows 2564 4 = true := by decide +kernel
private theorem part2568 : scoreRows 2568 4 = true := by decide +kernel
private theorem part2572 : scoreRows 2572 4 = true := by decide +kernel
private theorem part2576 : scoreRows 2576 4 = true := by decide +kernel
private theorem part2580 : scoreRows 2580 4 = true := by decide +kernel
private theorem part2584 : scoreRows 2584 4 = true := by decide +kernel
private theorem part2588 : scoreRows 2588 4 = true := by decide +kernel
private theorem part2592 : scoreRows 2592 4 = true := by decide +kernel
private theorem part2596 : scoreRows 2596 4 = true := by decide +kernel
private theorem part2600 : scoreRows 2600 4 = true := by decide +kernel
private theorem part2604 : scoreRows 2604 4 = true := by decide +kernel
private theorem part2608 : scoreRows 2608 4 = true := by decide +kernel
private theorem part2612 : scoreRows 2612 4 = true := by decide +kernel
private theorem part2616 : scoreRows 2616 4 = true := by decide +kernel
private theorem part2620 : scoreRows 2620 4 = true := by decide +kernel
theorem negativeFrom2560 (i : Nat) (lo : 2560 ≤ i) (hi : i < 2624) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h2592 : i < 2592
  · by_cases h2576 : i < 2576
    · by_cases h2568 : i < 2568
      · by_cases h2564 : i < 2564
        · exact scoreRows_spec part2560 i (by omega) (by omega)
        · exact scoreRows_spec part2564 i (by omega) (by omega)
      · by_cases h2572 : i < 2572
        · exact scoreRows_spec part2568 i (by omega) (by omega)
        · exact scoreRows_spec part2572 i (by omega) (by omega)
    · by_cases h2584 : i < 2584
      · by_cases h2580 : i < 2580
        · exact scoreRows_spec part2576 i (by omega) (by omega)
        · exact scoreRows_spec part2580 i (by omega) (by omega)
      · by_cases h2588 : i < 2588
        · exact scoreRows_spec part2584 i (by omega) (by omega)
        · exact scoreRows_spec part2588 i (by omega) (by omega)
  · by_cases h2608 : i < 2608
    · by_cases h2600 : i < 2600
      · by_cases h2596 : i < 2596
        · exact scoreRows_spec part2592 i (by omega) (by omega)
        · exact scoreRows_spec part2596 i (by omega) (by omega)
      · by_cases h2604 : i < 2604
        · exact scoreRows_spec part2600 i (by omega) (by omega)
        · exact scoreRows_spec part2604 i (by omega) (by omega)
    · by_cases h2616 : i < 2616
      · by_cases h2612 : i < 2612
        · exact scoreRows_spec part2608 i (by omega) (by omega)
        · exact scoreRows_spec part2612 i (by omega) (by omega)
      · by_cases h2620 : i < 2620
        · exact scoreRows_spec part2616 i (by omega) (by omega)
        · exact scoreRows_spec part2620 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
