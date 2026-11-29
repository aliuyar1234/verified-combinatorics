import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part3456 : scoreRows 3456 4 = true := by decide +kernel
private theorem part3460 : scoreRows 3460 4 = true := by decide +kernel
private theorem part3464 : scoreRows 3464 4 = true := by decide +kernel
private theorem part3468 : scoreRows 3468 4 = true := by decide +kernel
private theorem part3472 : scoreRows 3472 4 = true := by decide +kernel
private theorem part3476 : scoreRows 3476 4 = true := by decide +kernel
private theorem part3480 : scoreRows 3480 4 = true := by decide +kernel
private theorem part3484 : scoreRows 3484 4 = true := by decide +kernel
private theorem part3488 : scoreRows 3488 4 = true := by decide +kernel
private theorem part3492 : scoreRows 3492 4 = true := by decide +kernel
private theorem part3496 : scoreRows 3496 4 = true := by decide +kernel
private theorem part3500 : scoreRows 3500 4 = true := by decide +kernel
private theorem part3504 : scoreRows 3504 4 = true := by decide +kernel
private theorem part3508 : scoreRows 3508 4 = true := by decide +kernel
private theorem part3512 : scoreRows 3512 4 = true := by decide +kernel
private theorem part3516 : scoreRows 3516 4 = true := by decide +kernel
theorem negativeFrom3456 (i : Nat) (lo : 3456 ≤ i) (hi : i < 3520) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h3488 : i < 3488
  · by_cases h3472 : i < 3472
    · by_cases h3464 : i < 3464
      · by_cases h3460 : i < 3460
        · exact scoreRows_spec part3456 i (by omega) (by omega)
        · exact scoreRows_spec part3460 i (by omega) (by omega)
      · by_cases h3468 : i < 3468
        · exact scoreRows_spec part3464 i (by omega) (by omega)
        · exact scoreRows_spec part3468 i (by omega) (by omega)
    · by_cases h3480 : i < 3480
      · by_cases h3476 : i < 3476
        · exact scoreRows_spec part3472 i (by omega) (by omega)
        · exact scoreRows_spec part3476 i (by omega) (by omega)
      · by_cases h3484 : i < 3484
        · exact scoreRows_spec part3480 i (by omega) (by omega)
        · exact scoreRows_spec part3484 i (by omega) (by omega)
  · by_cases h3504 : i < 3504
    · by_cases h3496 : i < 3496
      · by_cases h3492 : i < 3492
        · exact scoreRows_spec part3488 i (by omega) (by omega)
        · exact scoreRows_spec part3492 i (by omega) (by omega)
      · by_cases h3500 : i < 3500
        · exact scoreRows_spec part3496 i (by omega) (by omega)
        · exact scoreRows_spec part3500 i (by omega) (by omega)
    · by_cases h3512 : i < 3512
      · by_cases h3508 : i < 3508
        · exact scoreRows_spec part3504 i (by omega) (by omega)
        · exact scoreRows_spec part3508 i (by omega) (by omega)
      · by_cases h3516 : i < 3516
        · exact scoreRows_spec part3512 i (by omega) (by omega)
        · exact scoreRows_spec part3516 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
