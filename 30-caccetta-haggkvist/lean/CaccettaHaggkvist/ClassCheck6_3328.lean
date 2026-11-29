import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part3328 : scoreRows 3328 4 = true := by decide +kernel
private theorem part3332 : scoreRows 3332 4 = true := by decide +kernel
private theorem part3336 : scoreRows 3336 4 = true := by decide +kernel
private theorem part3340 : scoreRows 3340 4 = true := by decide +kernel
private theorem part3344 : scoreRows 3344 4 = true := by decide +kernel
private theorem part3348 : scoreRows 3348 4 = true := by decide +kernel
private theorem part3352 : scoreRows 3352 4 = true := by decide +kernel
private theorem part3356 : scoreRows 3356 4 = true := by decide +kernel
private theorem part3360 : scoreRows 3360 4 = true := by decide +kernel
private theorem part3364 : scoreRows 3364 4 = true := by decide +kernel
private theorem part3368 : scoreRows 3368 4 = true := by decide +kernel
private theorem part3372 : scoreRows 3372 4 = true := by decide +kernel
private theorem part3376 : scoreRows 3376 4 = true := by decide +kernel
private theorem part3380 : scoreRows 3380 4 = true := by decide +kernel
private theorem part3384 : scoreRows 3384 4 = true := by decide +kernel
private theorem part3388 : scoreRows 3388 4 = true := by decide +kernel
theorem negativeFrom3328 (i : Nat) (lo : 3328 ≤ i) (hi : i < 3392) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h3360 : i < 3360
  · by_cases h3344 : i < 3344
    · by_cases h3336 : i < 3336
      · by_cases h3332 : i < 3332
        · exact scoreRows_spec part3328 i (by omega) (by omega)
        · exact scoreRows_spec part3332 i (by omega) (by omega)
      · by_cases h3340 : i < 3340
        · exact scoreRows_spec part3336 i (by omega) (by omega)
        · exact scoreRows_spec part3340 i (by omega) (by omega)
    · by_cases h3352 : i < 3352
      · by_cases h3348 : i < 3348
        · exact scoreRows_spec part3344 i (by omega) (by omega)
        · exact scoreRows_spec part3348 i (by omega) (by omega)
      · by_cases h3356 : i < 3356
        · exact scoreRows_spec part3352 i (by omega) (by omega)
        · exact scoreRows_spec part3356 i (by omega) (by omega)
  · by_cases h3376 : i < 3376
    · by_cases h3368 : i < 3368
      · by_cases h3364 : i < 3364
        · exact scoreRows_spec part3360 i (by omega) (by omega)
        · exact scoreRows_spec part3364 i (by omega) (by omega)
      · by_cases h3372 : i < 3372
        · exact scoreRows_spec part3368 i (by omega) (by omega)
        · exact scoreRows_spec part3372 i (by omega) (by omega)
    · by_cases h3384 : i < 3384
      · by_cases h3380 : i < 3380
        · exact scoreRows_spec part3376 i (by omega) (by omega)
        · exact scoreRows_spec part3380 i (by omega) (by omega)
      · by_cases h3388 : i < 3388
        · exact scoreRows_spec part3384 i (by omega) (by omega)
        · exact scoreRows_spec part3388 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
