import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part3648 : scoreRows 3648 4 = true := by decide +kernel
private theorem part3652 : scoreRows 3652 4 = true := by decide +kernel
private theorem part3656 : scoreRows 3656 4 = true := by decide +kernel
private theorem part3660 : scoreRows 3660 4 = true := by decide +kernel
private theorem part3664 : scoreRows 3664 4 = true := by decide +kernel
private theorem part3668 : scoreRows 3668 4 = true := by decide +kernel
private theorem part3672 : scoreRows 3672 4 = true := by decide +kernel
private theorem part3676 : scoreRows 3676 4 = true := by decide +kernel
private theorem part3680 : scoreRows 3680 4 = true := by decide +kernel
private theorem part3684 : scoreRows 3684 4 = true := by decide +kernel
private theorem part3688 : scoreRows 3688 4 = true := by decide +kernel
private theorem part3692 : scoreRows 3692 4 = true := by decide +kernel
private theorem part3696 : scoreRows 3696 4 = true := by decide +kernel
private theorem part3700 : scoreRows 3700 4 = true := by decide +kernel
private theorem part3704 : scoreRows 3704 4 = true := by decide +kernel
private theorem part3708 : scoreRows 3708 4 = true := by decide +kernel
theorem negativeFrom3648 (i : Nat) (lo : 3648 ≤ i) (hi : i < 3712) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h3680 : i < 3680
  · by_cases h3664 : i < 3664
    · by_cases h3656 : i < 3656
      · by_cases h3652 : i < 3652
        · exact scoreRows_spec part3648 i (by omega) (by omega)
        · exact scoreRows_spec part3652 i (by omega) (by omega)
      · by_cases h3660 : i < 3660
        · exact scoreRows_spec part3656 i (by omega) (by omega)
        · exact scoreRows_spec part3660 i (by omega) (by omega)
    · by_cases h3672 : i < 3672
      · by_cases h3668 : i < 3668
        · exact scoreRows_spec part3664 i (by omega) (by omega)
        · exact scoreRows_spec part3668 i (by omega) (by omega)
      · by_cases h3676 : i < 3676
        · exact scoreRows_spec part3672 i (by omega) (by omega)
        · exact scoreRows_spec part3676 i (by omega) (by omega)
  · by_cases h3696 : i < 3696
    · by_cases h3688 : i < 3688
      · by_cases h3684 : i < 3684
        · exact scoreRows_spec part3680 i (by omega) (by omega)
        · exact scoreRows_spec part3684 i (by omega) (by omega)
      · by_cases h3692 : i < 3692
        · exact scoreRows_spec part3688 i (by omega) (by omega)
        · exact scoreRows_spec part3692 i (by omega) (by omega)
    · by_cases h3704 : i < 3704
      · by_cases h3700 : i < 3700
        · exact scoreRows_spec part3696 i (by omega) (by omega)
        · exact scoreRows_spec part3700 i (by omega) (by omega)
      · by_cases h3708 : i < 3708
        · exact scoreRows_spec part3704 i (by omega) (by omega)
        · exact scoreRows_spec part3708 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
