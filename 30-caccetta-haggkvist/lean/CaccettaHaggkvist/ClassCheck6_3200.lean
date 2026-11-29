import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part3200 : scoreRows 3200 4 = true := by decide +kernel
private theorem part3204 : scoreRows 3204 4 = true := by decide +kernel
private theorem part3208 : scoreRows 3208 4 = true := by decide +kernel
private theorem part3212 : scoreRows 3212 4 = true := by decide +kernel
private theorem part3216 : scoreRows 3216 4 = true := by decide +kernel
private theorem part3220 : scoreRows 3220 4 = true := by decide +kernel
private theorem part3224 : scoreRows 3224 4 = true := by decide +kernel
private theorem part3228 : scoreRows 3228 4 = true := by decide +kernel
private theorem part3232 : scoreRows 3232 4 = true := by decide +kernel
private theorem part3236 : scoreRows 3236 4 = true := by decide +kernel
private theorem part3240 : scoreRows 3240 4 = true := by decide +kernel
private theorem part3244 : scoreRows 3244 4 = true := by decide +kernel
private theorem part3248 : scoreRows 3248 4 = true := by decide +kernel
private theorem part3252 : scoreRows 3252 4 = true := by decide +kernel
private theorem part3256 : scoreRows 3256 4 = true := by decide +kernel
private theorem part3260 : scoreRows 3260 4 = true := by decide +kernel
theorem negativeFrom3200 (i : Nat) (lo : 3200 ≤ i) (hi : i < 3264) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h3232 : i < 3232
  · by_cases h3216 : i < 3216
    · by_cases h3208 : i < 3208
      · by_cases h3204 : i < 3204
        · exact scoreRows_spec part3200 i (by omega) (by omega)
        · exact scoreRows_spec part3204 i (by omega) (by omega)
      · by_cases h3212 : i < 3212
        · exact scoreRows_spec part3208 i (by omega) (by omega)
        · exact scoreRows_spec part3212 i (by omega) (by omega)
    · by_cases h3224 : i < 3224
      · by_cases h3220 : i < 3220
        · exact scoreRows_spec part3216 i (by omega) (by omega)
        · exact scoreRows_spec part3220 i (by omega) (by omega)
      · by_cases h3228 : i < 3228
        · exact scoreRows_spec part3224 i (by omega) (by omega)
        · exact scoreRows_spec part3228 i (by omega) (by omega)
  · by_cases h3248 : i < 3248
    · by_cases h3240 : i < 3240
      · by_cases h3236 : i < 3236
        · exact scoreRows_spec part3232 i (by omega) (by omega)
        · exact scoreRows_spec part3236 i (by omega) (by omega)
      · by_cases h3244 : i < 3244
        · exact scoreRows_spec part3240 i (by omega) (by omega)
        · exact scoreRows_spec part3244 i (by omega) (by omega)
    · by_cases h3256 : i < 3256
      · by_cases h3252 : i < 3252
        · exact scoreRows_spec part3248 i (by omega) (by omega)
        · exact scoreRows_spec part3252 i (by omega) (by omega)
      · by_cases h3260 : i < 3260
        · exact scoreRows_spec part3256 i (by omega) (by omega)
        · exact scoreRows_spec part3260 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
