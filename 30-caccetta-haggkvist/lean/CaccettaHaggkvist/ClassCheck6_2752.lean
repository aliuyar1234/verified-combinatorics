import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part2752 : scoreRows 2752 4 = true := by decide +kernel
private theorem part2756 : scoreRows 2756 4 = true := by decide +kernel
private theorem part2760 : scoreRows 2760 4 = true := by decide +kernel
private theorem part2764 : scoreRows 2764 4 = true := by decide +kernel
private theorem part2768 : scoreRows 2768 4 = true := by decide +kernel
private theorem part2772 : scoreRows 2772 4 = true := by decide +kernel
private theorem part2776 : scoreRows 2776 4 = true := by decide +kernel
private theorem part2780 : scoreRows 2780 4 = true := by decide +kernel
private theorem part2784 : scoreRows 2784 4 = true := by decide +kernel
private theorem part2788 : scoreRows 2788 4 = true := by decide +kernel
private theorem part2792 : scoreRows 2792 4 = true := by decide +kernel
private theorem part2796 : scoreRows 2796 4 = true := by decide +kernel
private theorem part2800 : scoreRows 2800 4 = true := by decide +kernel
private theorem part2804 : scoreRows 2804 4 = true := by decide +kernel
private theorem part2808 : scoreRows 2808 4 = true := by decide +kernel
private theorem part2812 : scoreRows 2812 4 = true := by decide +kernel
theorem negativeFrom2752 (i : Nat) (lo : 2752 ≤ i) (hi : i < 2816) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h2784 : i < 2784
  · by_cases h2768 : i < 2768
    · by_cases h2760 : i < 2760
      · by_cases h2756 : i < 2756
        · exact scoreRows_spec part2752 i (by omega) (by omega)
        · exact scoreRows_spec part2756 i (by omega) (by omega)
      · by_cases h2764 : i < 2764
        · exact scoreRows_spec part2760 i (by omega) (by omega)
        · exact scoreRows_spec part2764 i (by omega) (by omega)
    · by_cases h2776 : i < 2776
      · by_cases h2772 : i < 2772
        · exact scoreRows_spec part2768 i (by omega) (by omega)
        · exact scoreRows_spec part2772 i (by omega) (by omega)
      · by_cases h2780 : i < 2780
        · exact scoreRows_spec part2776 i (by omega) (by omega)
        · exact scoreRows_spec part2780 i (by omega) (by omega)
  · by_cases h2800 : i < 2800
    · by_cases h2792 : i < 2792
      · by_cases h2788 : i < 2788
        · exact scoreRows_spec part2784 i (by omega) (by omega)
        · exact scoreRows_spec part2788 i (by omega) (by omega)
      · by_cases h2796 : i < 2796
        · exact scoreRows_spec part2792 i (by omega) (by omega)
        · exact scoreRows_spec part2796 i (by omega) (by omega)
    · by_cases h2808 : i < 2808
      · by_cases h2804 : i < 2804
        · exact scoreRows_spec part2800 i (by omega) (by omega)
        · exact scoreRows_spec part2804 i (by omega) (by omega)
      · by_cases h2812 : i < 2812
        · exact scoreRows_spec part2808 i (by omega) (by omega)
        · exact scoreRows_spec part2812 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
