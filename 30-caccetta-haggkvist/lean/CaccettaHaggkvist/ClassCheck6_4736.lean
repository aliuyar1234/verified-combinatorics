import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part4736 : scoreRows 4736 4 = true := by decide +kernel
private theorem part4740 : scoreRows 4740 4 = true := by decide +kernel
private theorem part4744 : scoreRows 4744 4 = true := by decide +kernel
private theorem part4748 : scoreRows 4748 4 = true := by decide +kernel
private theorem part4752 : scoreRows 4752 4 = true := by decide +kernel
private theorem part4756 : scoreRows 4756 4 = true := by decide +kernel
private theorem part4760 : scoreRows 4760 4 = true := by decide +kernel
private theorem part4764 : scoreRows 4764 4 = true := by decide +kernel
private theorem part4768 : scoreRows 4768 4 = true := by decide +kernel
private theorem part4772 : scoreRows 4772 4 = true := by decide +kernel
private theorem part4776 : scoreRows 4776 4 = true := by decide +kernel
private theorem part4780 : scoreRows 4780 4 = true := by decide +kernel
private theorem part4784 : scoreRows 4784 4 = true := by decide +kernel
private theorem part4788 : scoreRows 4788 4 = true := by decide +kernel
private theorem part4792 : scoreRows 4792 4 = true := by decide +kernel
private theorem part4796 : scoreRows 4796 4 = true := by decide +kernel
theorem negativeFrom4736 (i : Nat) (lo : 4736 ≤ i) (hi : i < 4800) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h4768 : i < 4768
  · by_cases h4752 : i < 4752
    · by_cases h4744 : i < 4744
      · by_cases h4740 : i < 4740
        · exact scoreRows_spec part4736 i (by omega) (by omega)
        · exact scoreRows_spec part4740 i (by omega) (by omega)
      · by_cases h4748 : i < 4748
        · exact scoreRows_spec part4744 i (by omega) (by omega)
        · exact scoreRows_spec part4748 i (by omega) (by omega)
    · by_cases h4760 : i < 4760
      · by_cases h4756 : i < 4756
        · exact scoreRows_spec part4752 i (by omega) (by omega)
        · exact scoreRows_spec part4756 i (by omega) (by omega)
      · by_cases h4764 : i < 4764
        · exact scoreRows_spec part4760 i (by omega) (by omega)
        · exact scoreRows_spec part4764 i (by omega) (by omega)
  · by_cases h4784 : i < 4784
    · by_cases h4776 : i < 4776
      · by_cases h4772 : i < 4772
        · exact scoreRows_spec part4768 i (by omega) (by omega)
        · exact scoreRows_spec part4772 i (by omega) (by omega)
      · by_cases h4780 : i < 4780
        · exact scoreRows_spec part4776 i (by omega) (by omega)
        · exact scoreRows_spec part4780 i (by omega) (by omega)
    · by_cases h4792 : i < 4792
      · by_cases h4788 : i < 4788
        · exact scoreRows_spec part4784 i (by omega) (by omega)
        · exact scoreRows_spec part4788 i (by omega) (by omega)
      · by_cases h4796 : i < 4796
        · exact scoreRows_spec part4792 i (by omega) (by omega)
        · exact scoreRows_spec part4796 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
