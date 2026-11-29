import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part4160 : scoreRows 4160 4 = true := by decide +kernel
private theorem part4164 : scoreRows 4164 4 = true := by decide +kernel
private theorem part4168 : scoreRows 4168 4 = true := by decide +kernel
private theorem part4172 : scoreRows 4172 4 = true := by decide +kernel
private theorem part4176 : scoreRows 4176 4 = true := by decide +kernel
private theorem part4180 : scoreRows 4180 4 = true := by decide +kernel
private theorem part4184 : scoreRows 4184 4 = true := by decide +kernel
private theorem part4188 : scoreRows 4188 4 = true := by decide +kernel
private theorem part4192 : scoreRows 4192 4 = true := by decide +kernel
private theorem part4196 : scoreRows 4196 4 = true := by decide +kernel
private theorem part4200 : scoreRows 4200 4 = true := by decide +kernel
private theorem part4204 : scoreRows 4204 4 = true := by decide +kernel
private theorem part4208 : scoreRows 4208 4 = true := by decide +kernel
private theorem part4212 : scoreRows 4212 4 = true := by decide +kernel
private theorem part4216 : scoreRows 4216 4 = true := by decide +kernel
private theorem part4220 : scoreRows 4220 4 = true := by decide +kernel
theorem negativeFrom4160 (i : Nat) (lo : 4160 ≤ i) (hi : i < 4224) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h4192 : i < 4192
  · by_cases h4176 : i < 4176
    · by_cases h4168 : i < 4168
      · by_cases h4164 : i < 4164
        · exact scoreRows_spec part4160 i (by omega) (by omega)
        · exact scoreRows_spec part4164 i (by omega) (by omega)
      · by_cases h4172 : i < 4172
        · exact scoreRows_spec part4168 i (by omega) (by omega)
        · exact scoreRows_spec part4172 i (by omega) (by omega)
    · by_cases h4184 : i < 4184
      · by_cases h4180 : i < 4180
        · exact scoreRows_spec part4176 i (by omega) (by omega)
        · exact scoreRows_spec part4180 i (by omega) (by omega)
      · by_cases h4188 : i < 4188
        · exact scoreRows_spec part4184 i (by omega) (by omega)
        · exact scoreRows_spec part4188 i (by omega) (by omega)
  · by_cases h4208 : i < 4208
    · by_cases h4200 : i < 4200
      · by_cases h4196 : i < 4196
        · exact scoreRows_spec part4192 i (by omega) (by omega)
        · exact scoreRows_spec part4196 i (by omega) (by omega)
      · by_cases h4204 : i < 4204
        · exact scoreRows_spec part4200 i (by omega) (by omega)
        · exact scoreRows_spec part4204 i (by omega) (by omega)
    · by_cases h4216 : i < 4216
      · by_cases h4212 : i < 4212
        · exact scoreRows_spec part4208 i (by omega) (by omega)
        · exact scoreRows_spec part4212 i (by omega) (by omega)
      · by_cases h4220 : i < 4220
        · exact scoreRows_spec part4216 i (by omega) (by omega)
        · exact scoreRows_spec part4220 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
