import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part768 : scoreRows 768 4 = true := by decide +kernel
private theorem part772 : scoreRows 772 4 = true := by decide +kernel
private theorem part776 : scoreRows 776 4 = true := by decide +kernel
private theorem part780 : scoreRows 780 4 = true := by decide +kernel
private theorem part784 : scoreRows 784 4 = true := by decide +kernel
private theorem part788 : scoreRows 788 4 = true := by decide +kernel
private theorem part792 : scoreRows 792 4 = true := by decide +kernel
private theorem part796 : scoreRows 796 4 = true := by decide +kernel
private theorem part800 : scoreRows 800 4 = true := by decide +kernel
private theorem part804 : scoreRows 804 4 = true := by decide +kernel
private theorem part808 : scoreRows 808 4 = true := by decide +kernel
private theorem part812 : scoreRows 812 4 = true := by decide +kernel
private theorem part816 : scoreRows 816 4 = true := by decide +kernel
private theorem part820 : scoreRows 820 4 = true := by decide +kernel
private theorem part824 : scoreRows 824 4 = true := by decide +kernel
private theorem part828 : scoreRows 828 4 = true := by decide +kernel
theorem negativeFrom768 (i : Nat) (lo : 768 ≤ i) (hi : i < 832) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h800 : i < 800
  · by_cases h784 : i < 784
    · by_cases h776 : i < 776
      · by_cases h772 : i < 772
        · exact scoreRows_spec part768 i (by omega) (by omega)
        · exact scoreRows_spec part772 i (by omega) (by omega)
      · by_cases h780 : i < 780
        · exact scoreRows_spec part776 i (by omega) (by omega)
        · exact scoreRows_spec part780 i (by omega) (by omega)
    · by_cases h792 : i < 792
      · by_cases h788 : i < 788
        · exact scoreRows_spec part784 i (by omega) (by omega)
        · exact scoreRows_spec part788 i (by omega) (by omega)
      · by_cases h796 : i < 796
        · exact scoreRows_spec part792 i (by omega) (by omega)
        · exact scoreRows_spec part796 i (by omega) (by omega)
  · by_cases h816 : i < 816
    · by_cases h808 : i < 808
      · by_cases h804 : i < 804
        · exact scoreRows_spec part800 i (by omega) (by omega)
        · exact scoreRows_spec part804 i (by omega) (by omega)
      · by_cases h812 : i < 812
        · exact scoreRows_spec part808 i (by omega) (by omega)
        · exact scoreRows_spec part812 i (by omega) (by omega)
    · by_cases h824 : i < 824
      · by_cases h820 : i < 820
        · exact scoreRows_spec part816 i (by omega) (by omega)
        · exact scoreRows_spec part820 i (by omega) (by omega)
      · by_cases h828 : i < 828
        · exact scoreRows_spec part824 i (by omega) (by omega)
        · exact scoreRows_spec part828 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
