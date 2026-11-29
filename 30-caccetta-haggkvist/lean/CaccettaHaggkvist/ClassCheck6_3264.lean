import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part3264 : scoreRows 3264 4 = true := by decide +kernel
private theorem part3268 : scoreRows 3268 4 = true := by decide +kernel
private theorem part3272 : scoreRows 3272 4 = true := by decide +kernel
private theorem part3276 : scoreRows 3276 4 = true := by decide +kernel
private theorem part3280 : scoreRows 3280 4 = true := by decide +kernel
private theorem part3284 : scoreRows 3284 4 = true := by decide +kernel
private theorem part3288 : scoreRows 3288 4 = true := by decide +kernel
private theorem part3292 : scoreRows 3292 4 = true := by decide +kernel
private theorem part3296 : scoreRows 3296 4 = true := by decide +kernel
private theorem part3300 : scoreRows 3300 4 = true := by decide +kernel
private theorem part3304 : scoreRows 3304 4 = true := by decide +kernel
private theorem part3308 : scoreRows 3308 4 = true := by decide +kernel
private theorem part3312 : scoreRows 3312 4 = true := by decide +kernel
private theorem part3316 : scoreRows 3316 4 = true := by decide +kernel
private theorem part3320 : scoreRows 3320 4 = true := by decide +kernel
private theorem part3324 : scoreRows 3324 4 = true := by decide +kernel
theorem negativeFrom3264 (i : Nat) (lo : 3264 ≤ i) (hi : i < 3328) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h3296 : i < 3296
  · by_cases h3280 : i < 3280
    · by_cases h3272 : i < 3272
      · by_cases h3268 : i < 3268
        · exact scoreRows_spec part3264 i (by omega) (by omega)
        · exact scoreRows_spec part3268 i (by omega) (by omega)
      · by_cases h3276 : i < 3276
        · exact scoreRows_spec part3272 i (by omega) (by omega)
        · exact scoreRows_spec part3276 i (by omega) (by omega)
    · by_cases h3288 : i < 3288
      · by_cases h3284 : i < 3284
        · exact scoreRows_spec part3280 i (by omega) (by omega)
        · exact scoreRows_spec part3284 i (by omega) (by omega)
      · by_cases h3292 : i < 3292
        · exact scoreRows_spec part3288 i (by omega) (by omega)
        · exact scoreRows_spec part3292 i (by omega) (by omega)
  · by_cases h3312 : i < 3312
    · by_cases h3304 : i < 3304
      · by_cases h3300 : i < 3300
        · exact scoreRows_spec part3296 i (by omega) (by omega)
        · exact scoreRows_spec part3300 i (by omega) (by omega)
      · by_cases h3308 : i < 3308
        · exact scoreRows_spec part3304 i (by omega) (by omega)
        · exact scoreRows_spec part3308 i (by omega) (by omega)
    · by_cases h3320 : i < 3320
      · by_cases h3316 : i < 3316
        · exact scoreRows_spec part3312 i (by omega) (by omega)
        · exact scoreRows_spec part3316 i (by omega) (by omega)
      · by_cases h3324 : i < 3324
        · exact scoreRows_spec part3320 i (by omega) (by omega)
        · exact scoreRows_spec part3324 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
