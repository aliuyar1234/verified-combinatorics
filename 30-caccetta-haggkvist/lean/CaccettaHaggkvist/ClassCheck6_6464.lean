import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part6464 : scoreRows 6464 4 = true := by decide +kernel
private theorem part6468 : scoreRows 6468 4 = true := by decide +kernel
private theorem part6472 : scoreRows 6472 4 = true := by decide +kernel
private theorem part6476 : scoreRows 6476 4 = true := by decide +kernel
private theorem part6480 : scoreRows 6480 4 = true := by decide +kernel
private theorem part6484 : scoreRows 6484 4 = true := by decide +kernel
private theorem part6488 : scoreRows 6488 4 = true := by decide +kernel
private theorem part6492 : scoreRows 6492 4 = true := by decide +kernel
private theorem part6496 : scoreRows 6496 4 = true := by decide +kernel
private theorem part6500 : scoreRows 6500 4 = true := by decide +kernel
private theorem part6504 : scoreRows 6504 4 = true := by decide +kernel
private theorem part6508 : scoreRows 6508 4 = true := by decide +kernel
private theorem part6512 : scoreRows 6512 4 = true := by decide +kernel
private theorem part6516 : scoreRows 6516 4 = true := by decide +kernel
private theorem part6520 : scoreRows 6520 4 = true := by decide +kernel
private theorem part6524 : scoreRows 6524 4 = true := by decide +kernel
theorem negativeFrom6464 (i : Nat) (lo : 6464 ≤ i) (hi : i < 6528) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h6496 : i < 6496
  · by_cases h6480 : i < 6480
    · by_cases h6472 : i < 6472
      · by_cases h6468 : i < 6468
        · exact scoreRows_spec part6464 i (by omega) (by omega)
        · exact scoreRows_spec part6468 i (by omega) (by omega)
      · by_cases h6476 : i < 6476
        · exact scoreRows_spec part6472 i (by omega) (by omega)
        · exact scoreRows_spec part6476 i (by omega) (by omega)
    · by_cases h6488 : i < 6488
      · by_cases h6484 : i < 6484
        · exact scoreRows_spec part6480 i (by omega) (by omega)
        · exact scoreRows_spec part6484 i (by omega) (by omega)
      · by_cases h6492 : i < 6492
        · exact scoreRows_spec part6488 i (by omega) (by omega)
        · exact scoreRows_spec part6492 i (by omega) (by omega)
  · by_cases h6512 : i < 6512
    · by_cases h6504 : i < 6504
      · by_cases h6500 : i < 6500
        · exact scoreRows_spec part6496 i (by omega) (by omega)
        · exact scoreRows_spec part6500 i (by omega) (by omega)
      · by_cases h6508 : i < 6508
        · exact scoreRows_spec part6504 i (by omega) (by omega)
        · exact scoreRows_spec part6508 i (by omega) (by omega)
    · by_cases h6520 : i < 6520
      · by_cases h6516 : i < 6516
        · exact scoreRows_spec part6512 i (by omega) (by omega)
        · exact scoreRows_spec part6516 i (by omega) (by omega)
      · by_cases h6524 : i < 6524
        · exact scoreRows_spec part6520 i (by omega) (by omega)
        · exact scoreRows_spec part6524 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
