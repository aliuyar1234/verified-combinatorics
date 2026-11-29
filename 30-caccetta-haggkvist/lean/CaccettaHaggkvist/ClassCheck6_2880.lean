import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part2880 : scoreRows 2880 4 = true := by decide +kernel
private theorem part2884 : scoreRows 2884 4 = true := by decide +kernel
private theorem part2888 : scoreRows 2888 4 = true := by decide +kernel
private theorem part2892 : scoreRows 2892 4 = true := by decide +kernel
private theorem part2896 : scoreRows 2896 4 = true := by decide +kernel
private theorem part2900 : scoreRows 2900 4 = true := by decide +kernel
private theorem part2904 : scoreRows 2904 4 = true := by decide +kernel
private theorem part2908 : scoreRows 2908 4 = true := by decide +kernel
private theorem part2912 : scoreRows 2912 4 = true := by decide +kernel
private theorem part2916 : scoreRows 2916 4 = true := by decide +kernel
private theorem part2920 : scoreRows 2920 4 = true := by decide +kernel
private theorem part2924 : scoreRows 2924 4 = true := by decide +kernel
private theorem part2928 : scoreRows 2928 4 = true := by decide +kernel
private theorem part2932 : scoreRows 2932 4 = true := by decide +kernel
private theorem part2936 : scoreRows 2936 4 = true := by decide +kernel
private theorem part2940 : scoreRows 2940 4 = true := by decide +kernel
theorem negativeFrom2880 (i : Nat) (lo : 2880 ≤ i) (hi : i < 2944) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h2912 : i < 2912
  · by_cases h2896 : i < 2896
    · by_cases h2888 : i < 2888
      · by_cases h2884 : i < 2884
        · exact scoreRows_spec part2880 i (by omega) (by omega)
        · exact scoreRows_spec part2884 i (by omega) (by omega)
      · by_cases h2892 : i < 2892
        · exact scoreRows_spec part2888 i (by omega) (by omega)
        · exact scoreRows_spec part2892 i (by omega) (by omega)
    · by_cases h2904 : i < 2904
      · by_cases h2900 : i < 2900
        · exact scoreRows_spec part2896 i (by omega) (by omega)
        · exact scoreRows_spec part2900 i (by omega) (by omega)
      · by_cases h2908 : i < 2908
        · exact scoreRows_spec part2904 i (by omega) (by omega)
        · exact scoreRows_spec part2908 i (by omega) (by omega)
  · by_cases h2928 : i < 2928
    · by_cases h2920 : i < 2920
      · by_cases h2916 : i < 2916
        · exact scoreRows_spec part2912 i (by omega) (by omega)
        · exact scoreRows_spec part2916 i (by omega) (by omega)
      · by_cases h2924 : i < 2924
        · exact scoreRows_spec part2920 i (by omega) (by omega)
        · exact scoreRows_spec part2924 i (by omega) (by omega)
    · by_cases h2936 : i < 2936
      · by_cases h2932 : i < 2932
        · exact scoreRows_spec part2928 i (by omega) (by omega)
        · exact scoreRows_spec part2932 i (by omega) (by omega)
      · by_cases h2940 : i < 2940
        · exact scoreRows_spec part2936 i (by omega) (by omega)
        · exact scoreRows_spec part2940 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
