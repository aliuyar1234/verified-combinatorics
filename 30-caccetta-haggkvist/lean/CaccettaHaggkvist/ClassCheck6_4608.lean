import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part4608 : scoreRows 4608 4 = true := by decide +kernel
private theorem part4612 : scoreRows 4612 4 = true := by decide +kernel
private theorem part4616 : scoreRows 4616 4 = true := by decide +kernel
private theorem part4620 : scoreRows 4620 4 = true := by decide +kernel
private theorem part4624 : scoreRows 4624 4 = true := by decide +kernel
private theorem part4628 : scoreRows 4628 4 = true := by decide +kernel
private theorem part4632 : scoreRows 4632 4 = true := by decide +kernel
private theorem part4636 : scoreRows 4636 4 = true := by decide +kernel
private theorem part4640 : scoreRows 4640 4 = true := by decide +kernel
private theorem part4644 : scoreRows 4644 4 = true := by decide +kernel
private theorem part4648 : scoreRows 4648 4 = true := by decide +kernel
private theorem part4652 : scoreRows 4652 4 = true := by decide +kernel
private theorem part4656 : scoreRows 4656 4 = true := by decide +kernel
private theorem part4660 : scoreRows 4660 4 = true := by decide +kernel
private theorem part4664 : scoreRows 4664 4 = true := by decide +kernel
private theorem part4668 : scoreRows 4668 4 = true := by decide +kernel
theorem negativeFrom4608 (i : Nat) (lo : 4608 ≤ i) (hi : i < 4672) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h4640 : i < 4640
  · by_cases h4624 : i < 4624
    · by_cases h4616 : i < 4616
      · by_cases h4612 : i < 4612
        · exact scoreRows_spec part4608 i (by omega) (by omega)
        · exact scoreRows_spec part4612 i (by omega) (by omega)
      · by_cases h4620 : i < 4620
        · exact scoreRows_spec part4616 i (by omega) (by omega)
        · exact scoreRows_spec part4620 i (by omega) (by omega)
    · by_cases h4632 : i < 4632
      · by_cases h4628 : i < 4628
        · exact scoreRows_spec part4624 i (by omega) (by omega)
        · exact scoreRows_spec part4628 i (by omega) (by omega)
      · by_cases h4636 : i < 4636
        · exact scoreRows_spec part4632 i (by omega) (by omega)
        · exact scoreRows_spec part4636 i (by omega) (by omega)
  · by_cases h4656 : i < 4656
    · by_cases h4648 : i < 4648
      · by_cases h4644 : i < 4644
        · exact scoreRows_spec part4640 i (by omega) (by omega)
        · exact scoreRows_spec part4644 i (by omega) (by omega)
      · by_cases h4652 : i < 4652
        · exact scoreRows_spec part4648 i (by omega) (by omega)
        · exact scoreRows_spec part4652 i (by omega) (by omega)
    · by_cases h4664 : i < 4664
      · by_cases h4660 : i < 4660
        · exact scoreRows_spec part4656 i (by omega) (by omega)
        · exact scoreRows_spec part4660 i (by omega) (by omega)
      · by_cases h4668 : i < 4668
        · exact scoreRows_spec part4664 i (by omega) (by omega)
        · exact scoreRows_spec part4668 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
