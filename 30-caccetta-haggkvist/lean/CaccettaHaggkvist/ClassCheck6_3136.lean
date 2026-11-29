import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part3136 : scoreRows 3136 4 = true := by decide +kernel
private theorem part3140 : scoreRows 3140 4 = true := by decide +kernel
private theorem part3144 : scoreRows 3144 4 = true := by decide +kernel
private theorem part3148 : scoreRows 3148 4 = true := by decide +kernel
private theorem part3152 : scoreRows 3152 4 = true := by decide +kernel
private theorem part3156 : scoreRows 3156 4 = true := by decide +kernel
private theorem part3160 : scoreRows 3160 4 = true := by decide +kernel
private theorem part3164 : scoreRows 3164 4 = true := by decide +kernel
private theorem part3168 : scoreRows 3168 4 = true := by decide +kernel
private theorem part3172 : scoreRows 3172 4 = true := by decide +kernel
private theorem part3176 : scoreRows 3176 4 = true := by decide +kernel
private theorem part3180 : scoreRows 3180 4 = true := by decide +kernel
private theorem part3184 : scoreRows 3184 4 = true := by decide +kernel
private theorem part3188 : scoreRows 3188 4 = true := by decide +kernel
private theorem part3192 : scoreRows 3192 4 = true := by decide +kernel
private theorem part3196 : scoreRows 3196 4 = true := by decide +kernel
theorem negativeFrom3136 (i : Nat) (lo : 3136 ≤ i) (hi : i < 3200) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h3168 : i < 3168
  · by_cases h3152 : i < 3152
    · by_cases h3144 : i < 3144
      · by_cases h3140 : i < 3140
        · exact scoreRows_spec part3136 i (by omega) (by omega)
        · exact scoreRows_spec part3140 i (by omega) (by omega)
      · by_cases h3148 : i < 3148
        · exact scoreRows_spec part3144 i (by omega) (by omega)
        · exact scoreRows_spec part3148 i (by omega) (by omega)
    · by_cases h3160 : i < 3160
      · by_cases h3156 : i < 3156
        · exact scoreRows_spec part3152 i (by omega) (by omega)
        · exact scoreRows_spec part3156 i (by omega) (by omega)
      · by_cases h3164 : i < 3164
        · exact scoreRows_spec part3160 i (by omega) (by omega)
        · exact scoreRows_spec part3164 i (by omega) (by omega)
  · by_cases h3184 : i < 3184
    · by_cases h3176 : i < 3176
      · by_cases h3172 : i < 3172
        · exact scoreRows_spec part3168 i (by omega) (by omega)
        · exact scoreRows_spec part3172 i (by omega) (by omega)
      · by_cases h3180 : i < 3180
        · exact scoreRows_spec part3176 i (by omega) (by omega)
        · exact scoreRows_spec part3180 i (by omega) (by omega)
    · by_cases h3192 : i < 3192
      · by_cases h3188 : i < 3188
        · exact scoreRows_spec part3184 i (by omega) (by omega)
        · exact scoreRows_spec part3188 i (by omega) (by omega)
      · by_cases h3196 : i < 3196
        · exact scoreRows_spec part3192 i (by omega) (by omega)
        · exact scoreRows_spec part3196 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
