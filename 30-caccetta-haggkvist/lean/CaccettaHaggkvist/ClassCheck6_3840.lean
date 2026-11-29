import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part3840 : scoreRows 3840 4 = true := by decide +kernel
private theorem part3844 : scoreRows 3844 4 = true := by decide +kernel
private theorem part3848 : scoreRows 3848 4 = true := by decide +kernel
private theorem part3852 : scoreRows 3852 4 = true := by decide +kernel
private theorem part3856 : scoreRows 3856 4 = true := by decide +kernel
private theorem part3860 : scoreRows 3860 4 = true := by decide +kernel
private theorem part3864 : scoreRows 3864 4 = true := by decide +kernel
private theorem part3868 : scoreRows 3868 4 = true := by decide +kernel
private theorem part3872 : scoreRows 3872 4 = true := by decide +kernel
private theorem part3876 : scoreRows 3876 4 = true := by decide +kernel
private theorem part3880 : scoreRows 3880 4 = true := by decide +kernel
private theorem part3884 : scoreRows 3884 4 = true := by decide +kernel
private theorem part3888 : scoreRows 3888 4 = true := by decide +kernel
private theorem part3892 : scoreRows 3892 4 = true := by decide +kernel
private theorem part3896 : scoreRows 3896 4 = true := by decide +kernel
private theorem part3900 : scoreRows 3900 4 = true := by decide +kernel
theorem negativeFrom3840 (i : Nat) (lo : 3840 ≤ i) (hi : i < 3904) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h3872 : i < 3872
  · by_cases h3856 : i < 3856
    · by_cases h3848 : i < 3848
      · by_cases h3844 : i < 3844
        · exact scoreRows_spec part3840 i (by omega) (by omega)
        · exact scoreRows_spec part3844 i (by omega) (by omega)
      · by_cases h3852 : i < 3852
        · exact scoreRows_spec part3848 i (by omega) (by omega)
        · exact scoreRows_spec part3852 i (by omega) (by omega)
    · by_cases h3864 : i < 3864
      · by_cases h3860 : i < 3860
        · exact scoreRows_spec part3856 i (by omega) (by omega)
        · exact scoreRows_spec part3860 i (by omega) (by omega)
      · by_cases h3868 : i < 3868
        · exact scoreRows_spec part3864 i (by omega) (by omega)
        · exact scoreRows_spec part3868 i (by omega) (by omega)
  · by_cases h3888 : i < 3888
    · by_cases h3880 : i < 3880
      · by_cases h3876 : i < 3876
        · exact scoreRows_spec part3872 i (by omega) (by omega)
        · exact scoreRows_spec part3876 i (by omega) (by omega)
      · by_cases h3884 : i < 3884
        · exact scoreRows_spec part3880 i (by omega) (by omega)
        · exact scoreRows_spec part3884 i (by omega) (by omega)
    · by_cases h3896 : i < 3896
      · by_cases h3892 : i < 3892
        · exact scoreRows_spec part3888 i (by omega) (by omega)
        · exact scoreRows_spec part3892 i (by omega) (by omega)
      · by_cases h3900 : i < 3900
        · exact scoreRows_spec part3896 i (by omega) (by omega)
        · exact scoreRows_spec part3900 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
