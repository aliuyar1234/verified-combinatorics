import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part3520 : scoreRows 3520 4 = true := by decide +kernel
private theorem part3524 : scoreRows 3524 4 = true := by decide +kernel
private theorem part3528 : scoreRows 3528 4 = true := by decide +kernel
private theorem part3532 : scoreRows 3532 4 = true := by decide +kernel
private theorem part3536 : scoreRows 3536 4 = true := by decide +kernel
private theorem part3540 : scoreRows 3540 4 = true := by decide +kernel
private theorem part3544 : scoreRows 3544 4 = true := by decide +kernel
private theorem part3548 : scoreRows 3548 4 = true := by decide +kernel
private theorem part3552 : scoreRows 3552 4 = true := by decide +kernel
private theorem part3556 : scoreRows 3556 4 = true := by decide +kernel
private theorem part3560 : scoreRows 3560 4 = true := by decide +kernel
private theorem part3564 : scoreRows 3564 4 = true := by decide +kernel
private theorem part3568 : scoreRows 3568 4 = true := by decide +kernel
private theorem part3572 : scoreRows 3572 4 = true := by decide +kernel
private theorem part3576 : scoreRows 3576 4 = true := by decide +kernel
private theorem part3580 : scoreRows 3580 4 = true := by decide +kernel
theorem negativeFrom3520 (i : Nat) (lo : 3520 ≤ i) (hi : i < 3584) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h3552 : i < 3552
  · by_cases h3536 : i < 3536
    · by_cases h3528 : i < 3528
      · by_cases h3524 : i < 3524
        · exact scoreRows_spec part3520 i (by omega) (by omega)
        · exact scoreRows_spec part3524 i (by omega) (by omega)
      · by_cases h3532 : i < 3532
        · exact scoreRows_spec part3528 i (by omega) (by omega)
        · exact scoreRows_spec part3532 i (by omega) (by omega)
    · by_cases h3544 : i < 3544
      · by_cases h3540 : i < 3540
        · exact scoreRows_spec part3536 i (by omega) (by omega)
        · exact scoreRows_spec part3540 i (by omega) (by omega)
      · by_cases h3548 : i < 3548
        · exact scoreRows_spec part3544 i (by omega) (by omega)
        · exact scoreRows_spec part3548 i (by omega) (by omega)
  · by_cases h3568 : i < 3568
    · by_cases h3560 : i < 3560
      · by_cases h3556 : i < 3556
        · exact scoreRows_spec part3552 i (by omega) (by omega)
        · exact scoreRows_spec part3556 i (by omega) (by omega)
      · by_cases h3564 : i < 3564
        · exact scoreRows_spec part3560 i (by omega) (by omega)
        · exact scoreRows_spec part3564 i (by omega) (by omega)
    · by_cases h3576 : i < 3576
      · by_cases h3572 : i < 3572
        · exact scoreRows_spec part3568 i (by omega) (by omega)
        · exact scoreRows_spec part3572 i (by omega) (by omega)
      · by_cases h3580 : i < 3580
        · exact scoreRows_spec part3576 i (by omega) (by omega)
        · exact scoreRows_spec part3580 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
