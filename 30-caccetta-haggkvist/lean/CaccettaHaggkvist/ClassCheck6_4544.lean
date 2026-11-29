import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part4544 : scoreRows 4544 4 = true := by decide +kernel
private theorem part4548 : scoreRows 4548 4 = true := by decide +kernel
private theorem part4552 : scoreRows 4552 4 = true := by decide +kernel
private theorem part4556 : scoreRows 4556 4 = true := by decide +kernel
private theorem part4560 : scoreRows 4560 4 = true := by decide +kernel
private theorem part4564 : scoreRows 4564 4 = true := by decide +kernel
private theorem part4568 : scoreRows 4568 4 = true := by decide +kernel
private theorem part4572 : scoreRows 4572 4 = true := by decide +kernel
private theorem part4576 : scoreRows 4576 4 = true := by decide +kernel
private theorem part4580 : scoreRows 4580 4 = true := by decide +kernel
private theorem part4584 : scoreRows 4584 4 = true := by decide +kernel
private theorem part4588 : scoreRows 4588 4 = true := by decide +kernel
private theorem part4592 : scoreRows 4592 4 = true := by decide +kernel
private theorem part4596 : scoreRows 4596 4 = true := by decide +kernel
private theorem part4600 : scoreRows 4600 4 = true := by decide +kernel
private theorem part4604 : scoreRows 4604 4 = true := by decide +kernel
theorem negativeFrom4544 (i : Nat) (lo : 4544 ≤ i) (hi : i < 4608) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h4576 : i < 4576
  · by_cases h4560 : i < 4560
    · by_cases h4552 : i < 4552
      · by_cases h4548 : i < 4548
        · exact scoreRows_spec part4544 i (by omega) (by omega)
        · exact scoreRows_spec part4548 i (by omega) (by omega)
      · by_cases h4556 : i < 4556
        · exact scoreRows_spec part4552 i (by omega) (by omega)
        · exact scoreRows_spec part4556 i (by omega) (by omega)
    · by_cases h4568 : i < 4568
      · by_cases h4564 : i < 4564
        · exact scoreRows_spec part4560 i (by omega) (by omega)
        · exact scoreRows_spec part4564 i (by omega) (by omega)
      · by_cases h4572 : i < 4572
        · exact scoreRows_spec part4568 i (by omega) (by omega)
        · exact scoreRows_spec part4572 i (by omega) (by omega)
  · by_cases h4592 : i < 4592
    · by_cases h4584 : i < 4584
      · by_cases h4580 : i < 4580
        · exact scoreRows_spec part4576 i (by omega) (by omega)
        · exact scoreRows_spec part4580 i (by omega) (by omega)
      · by_cases h4588 : i < 4588
        · exact scoreRows_spec part4584 i (by omega) (by omega)
        · exact scoreRows_spec part4588 i (by omega) (by omega)
    · by_cases h4600 : i < 4600
      · by_cases h4596 : i < 4596
        · exact scoreRows_spec part4592 i (by omega) (by omega)
        · exact scoreRows_spec part4596 i (by omega) (by omega)
      · by_cases h4604 : i < 4604
        · exact scoreRows_spec part4600 i (by omega) (by omega)
        · exact scoreRows_spec part4604 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
