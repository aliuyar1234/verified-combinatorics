import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part1024 : scoreRows 1024 4 = true := by decide +kernel
private theorem part1028 : scoreRows 1028 4 = true := by decide +kernel
private theorem part1032 : scoreRows 1032 4 = true := by decide +kernel
private theorem part1036 : scoreRows 1036 4 = true := by decide +kernel
private theorem part1040 : scoreRows 1040 4 = true := by decide +kernel
private theorem part1044 : scoreRows 1044 4 = true := by decide +kernel
private theorem part1048 : scoreRows 1048 4 = true := by decide +kernel
private theorem part1052 : scoreRows 1052 4 = true := by decide +kernel
private theorem part1056 : scoreRows 1056 4 = true := by decide +kernel
private theorem part1060 : scoreRows 1060 4 = true := by decide +kernel
private theorem part1064 : scoreRows 1064 4 = true := by decide +kernel
private theorem part1068 : scoreRows 1068 4 = true := by decide +kernel
private theorem part1072 : scoreRows 1072 4 = true := by decide +kernel
private theorem part1076 : scoreRows 1076 4 = true := by decide +kernel
private theorem part1080 : scoreRows 1080 4 = true := by decide +kernel
private theorem part1084 : scoreRows 1084 4 = true := by decide +kernel
theorem negativeFrom1024 (i : Nat) (lo : 1024 ≤ i) (hi : i < 1088) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h1056 : i < 1056
  · by_cases h1040 : i < 1040
    · by_cases h1032 : i < 1032
      · by_cases h1028 : i < 1028
        · exact scoreRows_spec part1024 i (by omega) (by omega)
        · exact scoreRows_spec part1028 i (by omega) (by omega)
      · by_cases h1036 : i < 1036
        · exact scoreRows_spec part1032 i (by omega) (by omega)
        · exact scoreRows_spec part1036 i (by omega) (by omega)
    · by_cases h1048 : i < 1048
      · by_cases h1044 : i < 1044
        · exact scoreRows_spec part1040 i (by omega) (by omega)
        · exact scoreRows_spec part1044 i (by omega) (by omega)
      · by_cases h1052 : i < 1052
        · exact scoreRows_spec part1048 i (by omega) (by omega)
        · exact scoreRows_spec part1052 i (by omega) (by omega)
  · by_cases h1072 : i < 1072
    · by_cases h1064 : i < 1064
      · by_cases h1060 : i < 1060
        · exact scoreRows_spec part1056 i (by omega) (by omega)
        · exact scoreRows_spec part1060 i (by omega) (by omega)
      · by_cases h1068 : i < 1068
        · exact scoreRows_spec part1064 i (by omega) (by omega)
        · exact scoreRows_spec part1068 i (by omega) (by omega)
    · by_cases h1080 : i < 1080
      · by_cases h1076 : i < 1076
        · exact scoreRows_spec part1072 i (by omega) (by omega)
        · exact scoreRows_spec part1076 i (by omega) (by omega)
      · by_cases h1084 : i < 1084
        · exact scoreRows_spec part1080 i (by omega) (by omega)
        · exact scoreRows_spec part1084 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
