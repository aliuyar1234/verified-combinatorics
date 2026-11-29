import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part6144 : scoreRows 6144 4 = true := by decide +kernel
private theorem part6148 : scoreRows 6148 4 = true := by decide +kernel
private theorem part6152 : scoreRows 6152 4 = true := by decide +kernel
private theorem part6156 : scoreRows 6156 4 = true := by decide +kernel
private theorem part6160 : scoreRows 6160 4 = true := by decide +kernel
private theorem part6164 : scoreRows 6164 4 = true := by decide +kernel
private theorem part6168 : scoreRows 6168 4 = true := by decide +kernel
private theorem part6172 : scoreRows 6172 4 = true := by decide +kernel
private theorem part6176 : scoreRows 6176 4 = true := by decide +kernel
private theorem part6180 : scoreRows 6180 4 = true := by decide +kernel
private theorem part6184 : scoreRows 6184 4 = true := by decide +kernel
private theorem part6188 : scoreRows 6188 4 = true := by decide +kernel
private theorem part6192 : scoreRows 6192 4 = true := by decide +kernel
private theorem part6196 : scoreRows 6196 4 = true := by decide +kernel
private theorem part6200 : scoreRows 6200 4 = true := by decide +kernel
private theorem part6204 : scoreRows 6204 4 = true := by decide +kernel
theorem negativeFrom6144 (i : Nat) (lo : 6144 ≤ i) (hi : i < 6208) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h6176 : i < 6176
  · by_cases h6160 : i < 6160
    · by_cases h6152 : i < 6152
      · by_cases h6148 : i < 6148
        · exact scoreRows_spec part6144 i (by omega) (by omega)
        · exact scoreRows_spec part6148 i (by omega) (by omega)
      · by_cases h6156 : i < 6156
        · exact scoreRows_spec part6152 i (by omega) (by omega)
        · exact scoreRows_spec part6156 i (by omega) (by omega)
    · by_cases h6168 : i < 6168
      · by_cases h6164 : i < 6164
        · exact scoreRows_spec part6160 i (by omega) (by omega)
        · exact scoreRows_spec part6164 i (by omega) (by omega)
      · by_cases h6172 : i < 6172
        · exact scoreRows_spec part6168 i (by omega) (by omega)
        · exact scoreRows_spec part6172 i (by omega) (by omega)
  · by_cases h6192 : i < 6192
    · by_cases h6184 : i < 6184
      · by_cases h6180 : i < 6180
        · exact scoreRows_spec part6176 i (by omega) (by omega)
        · exact scoreRows_spec part6180 i (by omega) (by omega)
      · by_cases h6188 : i < 6188
        · exact scoreRows_spec part6184 i (by omega) (by omega)
        · exact scoreRows_spec part6188 i (by omega) (by omega)
    · by_cases h6200 : i < 6200
      · by_cases h6196 : i < 6196
        · exact scoreRows_spec part6192 i (by omega) (by omega)
        · exact scoreRows_spec part6196 i (by omega) (by omega)
      · by_cases h6204 : i < 6204
        · exact scoreRows_spec part6200 i (by omega) (by omega)
        · exact scoreRows_spec part6204 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
