import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part448 : scoreRows 448 4 = true := by decide +kernel
private theorem part452 : scoreRows 452 4 = true := by decide +kernel
private theorem part456 : scoreRows 456 4 = true := by decide +kernel
private theorem part460 : scoreRows 460 4 = true := by decide +kernel
private theorem part464 : scoreRows 464 4 = true := by decide +kernel
private theorem part468 : scoreRows 468 4 = true := by decide +kernel
private theorem part472 : scoreRows 472 4 = true := by decide +kernel
private theorem part476 : scoreRows 476 4 = true := by decide +kernel
private theorem part480 : scoreRows 480 4 = true := by decide +kernel
private theorem part484 : scoreRows 484 4 = true := by decide +kernel
private theorem part488 : scoreRows 488 4 = true := by decide +kernel
private theorem part492 : scoreRows 492 4 = true := by decide +kernel
private theorem part496 : scoreRows 496 4 = true := by decide +kernel
private theorem part500 : scoreRows 500 4 = true := by decide +kernel
private theorem part504 : scoreRows 504 4 = true := by decide +kernel
private theorem part508 : scoreRows 508 4 = true := by decide +kernel
theorem negativeFrom448 (i : Nat) (lo : 448 ≤ i) (hi : i < 512) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h480 : i < 480
  · by_cases h464 : i < 464
    · by_cases h456 : i < 456
      · by_cases h452 : i < 452
        · exact scoreRows_spec part448 i (by omega) (by omega)
        · exact scoreRows_spec part452 i (by omega) (by omega)
      · by_cases h460 : i < 460
        · exact scoreRows_spec part456 i (by omega) (by omega)
        · exact scoreRows_spec part460 i (by omega) (by omega)
    · by_cases h472 : i < 472
      · by_cases h468 : i < 468
        · exact scoreRows_spec part464 i (by omega) (by omega)
        · exact scoreRows_spec part468 i (by omega) (by omega)
      · by_cases h476 : i < 476
        · exact scoreRows_spec part472 i (by omega) (by omega)
        · exact scoreRows_spec part476 i (by omega) (by omega)
  · by_cases h496 : i < 496
    · by_cases h488 : i < 488
      · by_cases h484 : i < 484
        · exact scoreRows_spec part480 i (by omega) (by omega)
        · exact scoreRows_spec part484 i (by omega) (by omega)
      · by_cases h492 : i < 492
        · exact scoreRows_spec part488 i (by omega) (by omega)
        · exact scoreRows_spec part492 i (by omega) (by omega)
    · by_cases h504 : i < 504
      · by_cases h500 : i < 500
        · exact scoreRows_spec part496 i (by omega) (by omega)
        · exact scoreRows_spec part500 i (by omega) (by omega)
      · by_cases h508 : i < 508
        · exact scoreRows_spec part504 i (by omega) (by omega)
        · exact scoreRows_spec part508 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
