import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part5440 : scoreRows 5440 4 = true := by decide +kernel
private theorem part5444 : scoreRows 5444 4 = true := by decide +kernel
private theorem part5448 : scoreRows 5448 4 = true := by decide +kernel
private theorem part5452 : scoreRows 5452 4 = true := by decide +kernel
private theorem part5456 : scoreRows 5456 4 = true := by decide +kernel
private theorem part5460 : scoreRows 5460 4 = true := by decide +kernel
private theorem part5464 : scoreRows 5464 4 = true := by decide +kernel
private theorem part5468 : scoreRows 5468 4 = true := by decide +kernel
private theorem part5472 : scoreRows 5472 4 = true := by decide +kernel
private theorem part5476 : scoreRows 5476 4 = true := by decide +kernel
private theorem part5480 : scoreRows 5480 4 = true := by decide +kernel
private theorem part5484 : scoreRows 5484 4 = true := by decide +kernel
private theorem part5488 : scoreRows 5488 4 = true := by decide +kernel
private theorem part5492 : scoreRows 5492 4 = true := by decide +kernel
private theorem part5496 : scoreRows 5496 4 = true := by decide +kernel
private theorem part5500 : scoreRows 5500 4 = true := by decide +kernel
theorem negativeFrom5440 (i : Nat) (lo : 5440 ≤ i) (hi : i < 5504) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h5472 : i < 5472
  · by_cases h5456 : i < 5456
    · by_cases h5448 : i < 5448
      · by_cases h5444 : i < 5444
        · exact scoreRows_spec part5440 i (by omega) (by omega)
        · exact scoreRows_spec part5444 i (by omega) (by omega)
      · by_cases h5452 : i < 5452
        · exact scoreRows_spec part5448 i (by omega) (by omega)
        · exact scoreRows_spec part5452 i (by omega) (by omega)
    · by_cases h5464 : i < 5464
      · by_cases h5460 : i < 5460
        · exact scoreRows_spec part5456 i (by omega) (by omega)
        · exact scoreRows_spec part5460 i (by omega) (by omega)
      · by_cases h5468 : i < 5468
        · exact scoreRows_spec part5464 i (by omega) (by omega)
        · exact scoreRows_spec part5468 i (by omega) (by omega)
  · by_cases h5488 : i < 5488
    · by_cases h5480 : i < 5480
      · by_cases h5476 : i < 5476
        · exact scoreRows_spec part5472 i (by omega) (by omega)
        · exact scoreRows_spec part5476 i (by omega) (by omega)
      · by_cases h5484 : i < 5484
        · exact scoreRows_spec part5480 i (by omega) (by omega)
        · exact scoreRows_spec part5484 i (by omega) (by omega)
    · by_cases h5496 : i < 5496
      · by_cases h5492 : i < 5492
        · exact scoreRows_spec part5488 i (by omega) (by omega)
        · exact scoreRows_spec part5492 i (by omega) (by omega)
      · by_cases h5500 : i < 5500
        · exact scoreRows_spec part5496 i (by omega) (by omega)
        · exact scoreRows_spec part5500 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
