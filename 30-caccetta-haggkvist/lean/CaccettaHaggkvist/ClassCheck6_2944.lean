import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part2944 : scoreRows 2944 4 = true := by decide +kernel
private theorem part2948 : scoreRows 2948 4 = true := by decide +kernel
private theorem part2952 : scoreRows 2952 4 = true := by decide +kernel
private theorem part2956 : scoreRows 2956 4 = true := by decide +kernel
private theorem part2960 : scoreRows 2960 4 = true := by decide +kernel
private theorem part2964 : scoreRows 2964 4 = true := by decide +kernel
private theorem part2968 : scoreRows 2968 4 = true := by decide +kernel
private theorem part2972 : scoreRows 2972 4 = true := by decide +kernel
private theorem part2976 : scoreRows 2976 4 = true := by decide +kernel
private theorem part2980 : scoreRows 2980 4 = true := by decide +kernel
private theorem part2984 : scoreRows 2984 4 = true := by decide +kernel
private theorem part2988 : scoreRows 2988 4 = true := by decide +kernel
private theorem part2992 : scoreRows 2992 4 = true := by decide +kernel
private theorem part2996 : scoreRows 2996 4 = true := by decide +kernel
private theorem part3000 : scoreRows 3000 4 = true := by decide +kernel
private theorem part3004 : scoreRows 3004 4 = true := by decide +kernel
theorem negativeFrom2944 (i : Nat) (lo : 2944 ≤ i) (hi : i < 3008) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h2976 : i < 2976
  · by_cases h2960 : i < 2960
    · by_cases h2952 : i < 2952
      · by_cases h2948 : i < 2948
        · exact scoreRows_spec part2944 i (by omega) (by omega)
        · exact scoreRows_spec part2948 i (by omega) (by omega)
      · by_cases h2956 : i < 2956
        · exact scoreRows_spec part2952 i (by omega) (by omega)
        · exact scoreRows_spec part2956 i (by omega) (by omega)
    · by_cases h2968 : i < 2968
      · by_cases h2964 : i < 2964
        · exact scoreRows_spec part2960 i (by omega) (by omega)
        · exact scoreRows_spec part2964 i (by omega) (by omega)
      · by_cases h2972 : i < 2972
        · exact scoreRows_spec part2968 i (by omega) (by omega)
        · exact scoreRows_spec part2972 i (by omega) (by omega)
  · by_cases h2992 : i < 2992
    · by_cases h2984 : i < 2984
      · by_cases h2980 : i < 2980
        · exact scoreRows_spec part2976 i (by omega) (by omega)
        · exact scoreRows_spec part2980 i (by omega) (by omega)
      · by_cases h2988 : i < 2988
        · exact scoreRows_spec part2984 i (by omega) (by omega)
        · exact scoreRows_spec part2988 i (by omega) (by omega)
    · by_cases h3000 : i < 3000
      · by_cases h2996 : i < 2996
        · exact scoreRows_spec part2992 i (by omega) (by omega)
        · exact scoreRows_spec part2996 i (by omega) (by omega)
      · by_cases h3004 : i < 3004
        · exact scoreRows_spec part3000 i (by omega) (by omega)
        · exact scoreRows_spec part3004 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
