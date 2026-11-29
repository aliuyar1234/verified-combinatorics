import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part1088 : scoreRows 1088 4 = true := by decide +kernel
private theorem part1092 : scoreRows 1092 4 = true := by decide +kernel
private theorem part1096 : scoreRows 1096 4 = true := by decide +kernel
private theorem part1100 : scoreRows 1100 4 = true := by decide +kernel
private theorem part1104 : scoreRows 1104 4 = true := by decide +kernel
private theorem part1108 : scoreRows 1108 4 = true := by decide +kernel
private theorem part1112 : scoreRows 1112 4 = true := by decide +kernel
private theorem part1116 : scoreRows 1116 4 = true := by decide +kernel
private theorem part1120 : scoreRows 1120 4 = true := by decide +kernel
private theorem part1124 : scoreRows 1124 4 = true := by decide +kernel
private theorem part1128 : scoreRows 1128 4 = true := by decide +kernel
private theorem part1132 : scoreRows 1132 4 = true := by decide +kernel
private theorem part1136 : scoreRows 1136 4 = true := by decide +kernel
private theorem part1140 : scoreRows 1140 4 = true := by decide +kernel
private theorem part1144 : scoreRows 1144 4 = true := by decide +kernel
private theorem part1148 : scoreRows 1148 4 = true := by decide +kernel
theorem negativeFrom1088 (i : Nat) (lo : 1088 ≤ i) (hi : i < 1152) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h1120 : i < 1120
  · by_cases h1104 : i < 1104
    · by_cases h1096 : i < 1096
      · by_cases h1092 : i < 1092
        · exact scoreRows_spec part1088 i (by omega) (by omega)
        · exact scoreRows_spec part1092 i (by omega) (by omega)
      · by_cases h1100 : i < 1100
        · exact scoreRows_spec part1096 i (by omega) (by omega)
        · exact scoreRows_spec part1100 i (by omega) (by omega)
    · by_cases h1112 : i < 1112
      · by_cases h1108 : i < 1108
        · exact scoreRows_spec part1104 i (by omega) (by omega)
        · exact scoreRows_spec part1108 i (by omega) (by omega)
      · by_cases h1116 : i < 1116
        · exact scoreRows_spec part1112 i (by omega) (by omega)
        · exact scoreRows_spec part1116 i (by omega) (by omega)
  · by_cases h1136 : i < 1136
    · by_cases h1128 : i < 1128
      · by_cases h1124 : i < 1124
        · exact scoreRows_spec part1120 i (by omega) (by omega)
        · exact scoreRows_spec part1124 i (by omega) (by omega)
      · by_cases h1132 : i < 1132
        · exact scoreRows_spec part1128 i (by omega) (by omega)
        · exact scoreRows_spec part1132 i (by omega) (by omega)
    · by_cases h1144 : i < 1144
      · by_cases h1140 : i < 1140
        · exact scoreRows_spec part1136 i (by omega) (by omega)
        · exact scoreRows_spec part1140 i (by omega) (by omega)
      · by_cases h1148 : i < 1148
        · exact scoreRows_spec part1144 i (by omega) (by omega)
        · exact scoreRows_spec part1148 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
