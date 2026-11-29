import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part3776 : scoreRows 3776 4 = true := by decide +kernel
private theorem part3780 : scoreRows 3780 4 = true := by decide +kernel
private theorem part3784 : scoreRows 3784 4 = true := by decide +kernel
private theorem part3788 : scoreRows 3788 4 = true := by decide +kernel
private theorem part3792 : scoreRows 3792 4 = true := by decide +kernel
private theorem part3796 : scoreRows 3796 4 = true := by decide +kernel
private theorem part3800 : scoreRows 3800 4 = true := by decide +kernel
private theorem part3804 : scoreRows 3804 4 = true := by decide +kernel
private theorem part3808 : scoreRows 3808 4 = true := by decide +kernel
private theorem part3812 : scoreRows 3812 4 = true := by decide +kernel
private theorem part3816 : scoreRows 3816 4 = true := by decide +kernel
private theorem part3820 : scoreRows 3820 4 = true := by decide +kernel
private theorem part3824 : scoreRows 3824 4 = true := by decide +kernel
private theorem part3828 : scoreRows 3828 4 = true := by decide +kernel
private theorem part3832 : scoreRows 3832 4 = true := by decide +kernel
private theorem part3836 : scoreRows 3836 4 = true := by decide +kernel
theorem negativeFrom3776 (i : Nat) (lo : 3776 ≤ i) (hi : i < 3840) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h3808 : i < 3808
  · by_cases h3792 : i < 3792
    · by_cases h3784 : i < 3784
      · by_cases h3780 : i < 3780
        · exact scoreRows_spec part3776 i (by omega) (by omega)
        · exact scoreRows_spec part3780 i (by omega) (by omega)
      · by_cases h3788 : i < 3788
        · exact scoreRows_spec part3784 i (by omega) (by omega)
        · exact scoreRows_spec part3788 i (by omega) (by omega)
    · by_cases h3800 : i < 3800
      · by_cases h3796 : i < 3796
        · exact scoreRows_spec part3792 i (by omega) (by omega)
        · exact scoreRows_spec part3796 i (by omega) (by omega)
      · by_cases h3804 : i < 3804
        · exact scoreRows_spec part3800 i (by omega) (by omega)
        · exact scoreRows_spec part3804 i (by omega) (by omega)
  · by_cases h3824 : i < 3824
    · by_cases h3816 : i < 3816
      · by_cases h3812 : i < 3812
        · exact scoreRows_spec part3808 i (by omega) (by omega)
        · exact scoreRows_spec part3812 i (by omega) (by omega)
      · by_cases h3820 : i < 3820
        · exact scoreRows_spec part3816 i (by omega) (by omega)
        · exact scoreRows_spec part3820 i (by omega) (by omega)
    · by_cases h3832 : i < 3832
      · by_cases h3828 : i < 3828
        · exact scoreRows_spec part3824 i (by omega) (by omega)
        · exact scoreRows_spec part3828 i (by omega) (by omega)
      · by_cases h3836 : i < 3836
        · exact scoreRows_spec part3832 i (by omega) (by omega)
        · exact scoreRows_spec part3836 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
