import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part3712 : scoreRows 3712 4 = true := by decide +kernel
private theorem part3716 : scoreRows 3716 4 = true := by decide +kernel
private theorem part3720 : scoreRows 3720 4 = true := by decide +kernel
private theorem part3724 : scoreRows 3724 4 = true := by decide +kernel
private theorem part3728 : scoreRows 3728 4 = true := by decide +kernel
private theorem part3732 : scoreRows 3732 4 = true := by decide +kernel
private theorem part3736 : scoreRows 3736 4 = true := by decide +kernel
private theorem part3740 : scoreRows 3740 4 = true := by decide +kernel
private theorem part3744 : scoreRows 3744 4 = true := by decide +kernel
private theorem part3748 : scoreRows 3748 4 = true := by decide +kernel
private theorem part3752 : scoreRows 3752 4 = true := by decide +kernel
private theorem part3756 : scoreRows 3756 4 = true := by decide +kernel
private theorem part3760 : scoreRows 3760 4 = true := by decide +kernel
private theorem part3764 : scoreRows 3764 4 = true := by decide +kernel
private theorem part3768 : scoreRows 3768 4 = true := by decide +kernel
private theorem part3772 : scoreRows 3772 4 = true := by decide +kernel
theorem negativeFrom3712 (i : Nat) (lo : 3712 ≤ i) (hi : i < 3776) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h3744 : i < 3744
  · by_cases h3728 : i < 3728
    · by_cases h3720 : i < 3720
      · by_cases h3716 : i < 3716
        · exact scoreRows_spec part3712 i (by omega) (by omega)
        · exact scoreRows_spec part3716 i (by omega) (by omega)
      · by_cases h3724 : i < 3724
        · exact scoreRows_spec part3720 i (by omega) (by omega)
        · exact scoreRows_spec part3724 i (by omega) (by omega)
    · by_cases h3736 : i < 3736
      · by_cases h3732 : i < 3732
        · exact scoreRows_spec part3728 i (by omega) (by omega)
        · exact scoreRows_spec part3732 i (by omega) (by omega)
      · by_cases h3740 : i < 3740
        · exact scoreRows_spec part3736 i (by omega) (by omega)
        · exact scoreRows_spec part3740 i (by omega) (by omega)
  · by_cases h3760 : i < 3760
    · by_cases h3752 : i < 3752
      · by_cases h3748 : i < 3748
        · exact scoreRows_spec part3744 i (by omega) (by omega)
        · exact scoreRows_spec part3748 i (by omega) (by omega)
      · by_cases h3756 : i < 3756
        · exact scoreRows_spec part3752 i (by omega) (by omega)
        · exact scoreRows_spec part3756 i (by omega) (by omega)
    · by_cases h3768 : i < 3768
      · by_cases h3764 : i < 3764
        · exact scoreRows_spec part3760 i (by omega) (by omega)
        · exact scoreRows_spec part3764 i (by omega) (by omega)
      · by_cases h3772 : i < 3772
        · exact scoreRows_spec part3768 i (by omega) (by omega)
        · exact scoreRows_spec part3772 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
