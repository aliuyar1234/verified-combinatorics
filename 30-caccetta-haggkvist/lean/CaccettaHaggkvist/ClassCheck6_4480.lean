import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part4480 : scoreRows 4480 4 = true := by decide +kernel
private theorem part4484 : scoreRows 4484 4 = true := by decide +kernel
private theorem part4488 : scoreRows 4488 4 = true := by decide +kernel
private theorem part4492 : scoreRows 4492 4 = true := by decide +kernel
private theorem part4496 : scoreRows 4496 4 = true := by decide +kernel
private theorem part4500 : scoreRows 4500 4 = true := by decide +kernel
private theorem part4504 : scoreRows 4504 4 = true := by decide +kernel
private theorem part4508 : scoreRows 4508 4 = true := by decide +kernel
private theorem part4512 : scoreRows 4512 4 = true := by decide +kernel
private theorem part4516 : scoreRows 4516 4 = true := by decide +kernel
private theorem part4520 : scoreRows 4520 4 = true := by decide +kernel
private theorem part4524 : scoreRows 4524 4 = true := by decide +kernel
private theorem part4528 : scoreRows 4528 4 = true := by decide +kernel
private theorem part4532 : scoreRows 4532 4 = true := by decide +kernel
private theorem part4536 : scoreRows 4536 4 = true := by decide +kernel
private theorem part4540 : scoreRows 4540 4 = true := by decide +kernel
theorem negativeFrom4480 (i : Nat) (lo : 4480 ≤ i) (hi : i < 4544) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h4512 : i < 4512
  · by_cases h4496 : i < 4496
    · by_cases h4488 : i < 4488
      · by_cases h4484 : i < 4484
        · exact scoreRows_spec part4480 i (by omega) (by omega)
        · exact scoreRows_spec part4484 i (by omega) (by omega)
      · by_cases h4492 : i < 4492
        · exact scoreRows_spec part4488 i (by omega) (by omega)
        · exact scoreRows_spec part4492 i (by omega) (by omega)
    · by_cases h4504 : i < 4504
      · by_cases h4500 : i < 4500
        · exact scoreRows_spec part4496 i (by omega) (by omega)
        · exact scoreRows_spec part4500 i (by omega) (by omega)
      · by_cases h4508 : i < 4508
        · exact scoreRows_spec part4504 i (by omega) (by omega)
        · exact scoreRows_spec part4508 i (by omega) (by omega)
  · by_cases h4528 : i < 4528
    · by_cases h4520 : i < 4520
      · by_cases h4516 : i < 4516
        · exact scoreRows_spec part4512 i (by omega) (by omega)
        · exact scoreRows_spec part4516 i (by omega) (by omega)
      · by_cases h4524 : i < 4524
        · exact scoreRows_spec part4520 i (by omega) (by omega)
        · exact scoreRows_spec part4524 i (by omega) (by omega)
    · by_cases h4536 : i < 4536
      · by_cases h4532 : i < 4532
        · exact scoreRows_spec part4528 i (by omega) (by omega)
        · exact scoreRows_spec part4532 i (by omega) (by omega)
      · by_cases h4540 : i < 4540
        · exact scoreRows_spec part4536 i (by omega) (by omega)
        · exact scoreRows_spec part4540 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
