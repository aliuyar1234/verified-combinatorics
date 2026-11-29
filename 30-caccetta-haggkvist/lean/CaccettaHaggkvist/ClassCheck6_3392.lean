import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part3392 : scoreRows 3392 4 = true := by decide +kernel
private theorem part3396 : scoreRows 3396 4 = true := by decide +kernel
private theorem part3400 : scoreRows 3400 4 = true := by decide +kernel
private theorem part3404 : scoreRows 3404 4 = true := by decide +kernel
private theorem part3408 : scoreRows 3408 4 = true := by decide +kernel
private theorem part3412 : scoreRows 3412 4 = true := by decide +kernel
private theorem part3416 : scoreRows 3416 4 = true := by decide +kernel
private theorem part3420 : scoreRows 3420 4 = true := by decide +kernel
private theorem part3424 : scoreRows 3424 4 = true := by decide +kernel
private theorem part3428 : scoreRows 3428 4 = true := by decide +kernel
private theorem part3432 : scoreRows 3432 4 = true := by decide +kernel
private theorem part3436 : scoreRows 3436 4 = true := by decide +kernel
private theorem part3440 : scoreRows 3440 4 = true := by decide +kernel
private theorem part3444 : scoreRows 3444 4 = true := by decide +kernel
private theorem part3448 : scoreRows 3448 4 = true := by decide +kernel
private theorem part3452 : scoreRows 3452 4 = true := by decide +kernel
theorem negativeFrom3392 (i : Nat) (lo : 3392 ≤ i) (hi : i < 3456) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h3424 : i < 3424
  · by_cases h3408 : i < 3408
    · by_cases h3400 : i < 3400
      · by_cases h3396 : i < 3396
        · exact scoreRows_spec part3392 i (by omega) (by omega)
        · exact scoreRows_spec part3396 i (by omega) (by omega)
      · by_cases h3404 : i < 3404
        · exact scoreRows_spec part3400 i (by omega) (by omega)
        · exact scoreRows_spec part3404 i (by omega) (by omega)
    · by_cases h3416 : i < 3416
      · by_cases h3412 : i < 3412
        · exact scoreRows_spec part3408 i (by omega) (by omega)
        · exact scoreRows_spec part3412 i (by omega) (by omega)
      · by_cases h3420 : i < 3420
        · exact scoreRows_spec part3416 i (by omega) (by omega)
        · exact scoreRows_spec part3420 i (by omega) (by omega)
  · by_cases h3440 : i < 3440
    · by_cases h3432 : i < 3432
      · by_cases h3428 : i < 3428
        · exact scoreRows_spec part3424 i (by omega) (by omega)
        · exact scoreRows_spec part3428 i (by omega) (by omega)
      · by_cases h3436 : i < 3436
        · exact scoreRows_spec part3432 i (by omega) (by omega)
        · exact scoreRows_spec part3436 i (by omega) (by omega)
    · by_cases h3448 : i < 3448
      · by_cases h3444 : i < 3444
        · exact scoreRows_spec part3440 i (by omega) (by omega)
        · exact scoreRows_spec part3444 i (by omega) (by omega)
      · by_cases h3452 : i < 3452
        · exact scoreRows_spec part3448 i (by omega) (by omega)
        · exact scoreRows_spec part3452 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
