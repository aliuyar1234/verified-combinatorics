import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part1152 : scoreRows 1152 4 = true := by decide +kernel
private theorem part1156 : scoreRows 1156 4 = true := by decide +kernel
private theorem part1160 : scoreRows 1160 4 = true := by decide +kernel
private theorem part1164 : scoreRows 1164 4 = true := by decide +kernel
private theorem part1168 : scoreRows 1168 4 = true := by decide +kernel
private theorem part1172 : scoreRows 1172 4 = true := by decide +kernel
private theorem part1176 : scoreRows 1176 4 = true := by decide +kernel
private theorem part1180 : scoreRows 1180 4 = true := by decide +kernel
private theorem part1184 : scoreRows 1184 4 = true := by decide +kernel
private theorem part1188 : scoreRows 1188 4 = true := by decide +kernel
private theorem part1192 : scoreRows 1192 4 = true := by decide +kernel
private theorem part1196 : scoreRows 1196 4 = true := by decide +kernel
private theorem part1200 : scoreRows 1200 4 = true := by decide +kernel
private theorem part1204 : scoreRows 1204 4 = true := by decide +kernel
private theorem part1208 : scoreRows 1208 4 = true := by decide +kernel
private theorem part1212 : scoreRows 1212 4 = true := by decide +kernel
theorem negativeFrom1152 (i : Nat) (lo : 1152 ≤ i) (hi : i < 1216) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h1184 : i < 1184
  · by_cases h1168 : i < 1168
    · by_cases h1160 : i < 1160
      · by_cases h1156 : i < 1156
        · exact scoreRows_spec part1152 i (by omega) (by omega)
        · exact scoreRows_spec part1156 i (by omega) (by omega)
      · by_cases h1164 : i < 1164
        · exact scoreRows_spec part1160 i (by omega) (by omega)
        · exact scoreRows_spec part1164 i (by omega) (by omega)
    · by_cases h1176 : i < 1176
      · by_cases h1172 : i < 1172
        · exact scoreRows_spec part1168 i (by omega) (by omega)
        · exact scoreRows_spec part1172 i (by omega) (by omega)
      · by_cases h1180 : i < 1180
        · exact scoreRows_spec part1176 i (by omega) (by omega)
        · exact scoreRows_spec part1180 i (by omega) (by omega)
  · by_cases h1200 : i < 1200
    · by_cases h1192 : i < 1192
      · by_cases h1188 : i < 1188
        · exact scoreRows_spec part1184 i (by omega) (by omega)
        · exact scoreRows_spec part1188 i (by omega) (by omega)
      · by_cases h1196 : i < 1196
        · exact scoreRows_spec part1192 i (by omega) (by omega)
        · exact scoreRows_spec part1196 i (by omega) (by omega)
    · by_cases h1208 : i < 1208
      · by_cases h1204 : i < 1204
        · exact scoreRows_spec part1200 i (by omega) (by omega)
        · exact scoreRows_spec part1204 i (by omega) (by omega)
      · by_cases h1212 : i < 1212
        · exact scoreRows_spec part1208 i (by omega) (by omega)
        · exact scoreRows_spec part1212 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
