import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part3904 : scoreRows 3904 4 = true := by decide +kernel
private theorem part3908 : scoreRows 3908 4 = true := by decide +kernel
private theorem part3912 : scoreRows 3912 4 = true := by decide +kernel
private theorem part3916 : scoreRows 3916 4 = true := by decide +kernel
private theorem part3920 : scoreRows 3920 4 = true := by decide +kernel
private theorem part3924 : scoreRows 3924 4 = true := by decide +kernel
private theorem part3928 : scoreRows 3928 4 = true := by decide +kernel
private theorem part3932 : scoreRows 3932 4 = true := by decide +kernel
private theorem part3936 : scoreRows 3936 4 = true := by decide +kernel
private theorem part3940 : scoreRows 3940 4 = true := by decide +kernel
private theorem part3944 : scoreRows 3944 4 = true := by decide +kernel
private theorem part3948 : scoreRows 3948 4 = true := by decide +kernel
private theorem part3952 : scoreRows 3952 4 = true := by decide +kernel
private theorem part3956 : scoreRows 3956 4 = true := by decide +kernel
private theorem part3960 : scoreRows 3960 4 = true := by decide +kernel
private theorem part3964 : scoreRows 3964 4 = true := by decide +kernel
theorem negativeFrom3904 (i : Nat) (lo : 3904 ≤ i) (hi : i < 3968) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h3936 : i < 3936
  · by_cases h3920 : i < 3920
    · by_cases h3912 : i < 3912
      · by_cases h3908 : i < 3908
        · exact scoreRows_spec part3904 i (by omega) (by omega)
        · exact scoreRows_spec part3908 i (by omega) (by omega)
      · by_cases h3916 : i < 3916
        · exact scoreRows_spec part3912 i (by omega) (by omega)
        · exact scoreRows_spec part3916 i (by omega) (by omega)
    · by_cases h3928 : i < 3928
      · by_cases h3924 : i < 3924
        · exact scoreRows_spec part3920 i (by omega) (by omega)
        · exact scoreRows_spec part3924 i (by omega) (by omega)
      · by_cases h3932 : i < 3932
        · exact scoreRows_spec part3928 i (by omega) (by omega)
        · exact scoreRows_spec part3932 i (by omega) (by omega)
  · by_cases h3952 : i < 3952
    · by_cases h3944 : i < 3944
      · by_cases h3940 : i < 3940
        · exact scoreRows_spec part3936 i (by omega) (by omega)
        · exact scoreRows_spec part3940 i (by omega) (by omega)
      · by_cases h3948 : i < 3948
        · exact scoreRows_spec part3944 i (by omega) (by omega)
        · exact scoreRows_spec part3948 i (by omega) (by omega)
    · by_cases h3960 : i < 3960
      · by_cases h3956 : i < 3956
        · exact scoreRows_spec part3952 i (by omega) (by omega)
        · exact scoreRows_spec part3956 i (by omega) (by omega)
      · by_cases h3964 : i < 3964
        · exact scoreRows_spec part3960 i (by omega) (by omega)
        · exact scoreRows_spec part3964 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
