import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part512 : scoreRows 512 4 = true := by decide +kernel
private theorem part516 : scoreRows 516 4 = true := by decide +kernel
private theorem part520 : scoreRows 520 4 = true := by decide +kernel
private theorem part524 : scoreRows 524 4 = true := by decide +kernel
private theorem part528 : scoreRows 528 4 = true := by decide +kernel
private theorem part532 : scoreRows 532 4 = true := by decide +kernel
private theorem part536 : scoreRows 536 4 = true := by decide +kernel
private theorem part540 : scoreRows 540 4 = true := by decide +kernel
private theorem part544 : scoreRows 544 4 = true := by decide +kernel
private theorem part548 : scoreRows 548 4 = true := by decide +kernel
private theorem part552 : scoreRows 552 4 = true := by decide +kernel
private theorem part556 : scoreRows 556 4 = true := by decide +kernel
private theorem part560 : scoreRows 560 4 = true := by decide +kernel
private theorem part564 : scoreRows 564 4 = true := by decide +kernel
private theorem part568 : scoreRows 568 4 = true := by decide +kernel
private theorem part572 : scoreRows 572 4 = true := by decide +kernel
theorem negativeFrom512 (i : Nat) (lo : 512 ≤ i) (hi : i < 576) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h544 : i < 544
  · by_cases h528 : i < 528
    · by_cases h520 : i < 520
      · by_cases h516 : i < 516
        · exact scoreRows_spec part512 i (by omega) (by omega)
        · exact scoreRows_spec part516 i (by omega) (by omega)
      · by_cases h524 : i < 524
        · exact scoreRows_spec part520 i (by omega) (by omega)
        · exact scoreRows_spec part524 i (by omega) (by omega)
    · by_cases h536 : i < 536
      · by_cases h532 : i < 532
        · exact scoreRows_spec part528 i (by omega) (by omega)
        · exact scoreRows_spec part532 i (by omega) (by omega)
      · by_cases h540 : i < 540
        · exact scoreRows_spec part536 i (by omega) (by omega)
        · exact scoreRows_spec part540 i (by omega) (by omega)
  · by_cases h560 : i < 560
    · by_cases h552 : i < 552
      · by_cases h548 : i < 548
        · exact scoreRows_spec part544 i (by omega) (by omega)
        · exact scoreRows_spec part548 i (by omega) (by omega)
      · by_cases h556 : i < 556
        · exact scoreRows_spec part552 i (by omega) (by omega)
        · exact scoreRows_spec part556 i (by omega) (by omega)
    · by_cases h568 : i < 568
      · by_cases h564 : i < 564
        · exact scoreRows_spec part560 i (by omega) (by omega)
        · exact scoreRows_spec part564 i (by omega) (by omega)
      · by_cases h572 : i < 572
        · exact scoreRows_spec part568 i (by omega) (by omega)
        · exact scoreRows_spec part572 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
