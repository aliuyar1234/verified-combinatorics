import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part2624 : scoreRows 2624 4 = true := by decide +kernel
private theorem part2628 : scoreRows 2628 4 = true := by decide +kernel
private theorem part2632 : scoreRows 2632 4 = true := by decide +kernel
private theorem part2636 : scoreRows 2636 4 = true := by decide +kernel
private theorem part2640 : scoreRows 2640 4 = true := by decide +kernel
private theorem part2644 : scoreRows 2644 4 = true := by decide +kernel
private theorem part2648 : scoreRows 2648 4 = true := by decide +kernel
private theorem part2652 : scoreRows 2652 4 = true := by decide +kernel
private theorem part2656 : scoreRows 2656 4 = true := by decide +kernel
private theorem part2660 : scoreRows 2660 4 = true := by decide +kernel
private theorem part2664 : scoreRows 2664 4 = true := by decide +kernel
private theorem part2668 : scoreRows 2668 4 = true := by decide +kernel
private theorem part2672 : scoreRows 2672 4 = true := by decide +kernel
private theorem part2676 : scoreRows 2676 4 = true := by decide +kernel
private theorem part2680 : scoreRows 2680 4 = true := by decide +kernel
private theorem part2684 : scoreRows 2684 4 = true := by decide +kernel
theorem negativeFrom2624 (i : Nat) (lo : 2624 ≤ i) (hi : i < 2688) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h2656 : i < 2656
  · by_cases h2640 : i < 2640
    · by_cases h2632 : i < 2632
      · by_cases h2628 : i < 2628
        · exact scoreRows_spec part2624 i (by omega) (by omega)
        · exact scoreRows_spec part2628 i (by omega) (by omega)
      · by_cases h2636 : i < 2636
        · exact scoreRows_spec part2632 i (by omega) (by omega)
        · exact scoreRows_spec part2636 i (by omega) (by omega)
    · by_cases h2648 : i < 2648
      · by_cases h2644 : i < 2644
        · exact scoreRows_spec part2640 i (by omega) (by omega)
        · exact scoreRows_spec part2644 i (by omega) (by omega)
      · by_cases h2652 : i < 2652
        · exact scoreRows_spec part2648 i (by omega) (by omega)
        · exact scoreRows_spec part2652 i (by omega) (by omega)
  · by_cases h2672 : i < 2672
    · by_cases h2664 : i < 2664
      · by_cases h2660 : i < 2660
        · exact scoreRows_spec part2656 i (by omega) (by omega)
        · exact scoreRows_spec part2660 i (by omega) (by omega)
      · by_cases h2668 : i < 2668
        · exact scoreRows_spec part2664 i (by omega) (by omega)
        · exact scoreRows_spec part2668 i (by omega) (by omega)
    · by_cases h2680 : i < 2680
      · by_cases h2676 : i < 2676
        · exact scoreRows_spec part2672 i (by omega) (by omega)
        · exact scoreRows_spec part2676 i (by omega) (by omega)
      · by_cases h2684 : i < 2684
        · exact scoreRows_spec part2680 i (by omega) (by omega)
        · exact scoreRows_spec part2684 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
