import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part896 : scoreRows 896 4 = true := by decide +kernel
private theorem part900 : scoreRows 900 4 = true := by decide +kernel
private theorem part904 : scoreRows 904 4 = true := by decide +kernel
private theorem part908 : scoreRows 908 4 = true := by decide +kernel
private theorem part912 : scoreRows 912 4 = true := by decide +kernel
private theorem part916 : scoreRows 916 4 = true := by decide +kernel
private theorem part920 : scoreRows 920 4 = true := by decide +kernel
private theorem part924 : scoreRows 924 4 = true := by decide +kernel
private theorem part928 : scoreRows 928 4 = true := by decide +kernel
private theorem part932 : scoreRows 932 4 = true := by decide +kernel
private theorem part936 : scoreRows 936 4 = true := by decide +kernel
private theorem part940 : scoreRows 940 4 = true := by decide +kernel
private theorem part944 : scoreRows 944 4 = true := by decide +kernel
private theorem part948 : scoreRows 948 4 = true := by decide +kernel
private theorem part952 : scoreRows 952 4 = true := by decide +kernel
private theorem part956 : scoreRows 956 4 = true := by decide +kernel
theorem negativeFrom896 (i : Nat) (lo : 896 ≤ i) (hi : i < 960) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h928 : i < 928
  · by_cases h912 : i < 912
    · by_cases h904 : i < 904
      · by_cases h900 : i < 900
        · exact scoreRows_spec part896 i (by omega) (by omega)
        · exact scoreRows_spec part900 i (by omega) (by omega)
      · by_cases h908 : i < 908
        · exact scoreRows_spec part904 i (by omega) (by omega)
        · exact scoreRows_spec part908 i (by omega) (by omega)
    · by_cases h920 : i < 920
      · by_cases h916 : i < 916
        · exact scoreRows_spec part912 i (by omega) (by omega)
        · exact scoreRows_spec part916 i (by omega) (by omega)
      · by_cases h924 : i < 924
        · exact scoreRows_spec part920 i (by omega) (by omega)
        · exact scoreRows_spec part924 i (by omega) (by omega)
  · by_cases h944 : i < 944
    · by_cases h936 : i < 936
      · by_cases h932 : i < 932
        · exact scoreRows_spec part928 i (by omega) (by omega)
        · exact scoreRows_spec part932 i (by omega) (by omega)
      · by_cases h940 : i < 940
        · exact scoreRows_spec part936 i (by omega) (by omega)
        · exact scoreRows_spec part940 i (by omega) (by omega)
    · by_cases h952 : i < 952
      · by_cases h948 : i < 948
        · exact scoreRows_spec part944 i (by omega) (by omega)
        · exact scoreRows_spec part948 i (by omega) (by omega)
      · by_cases h956 : i < 956
        · exact scoreRows_spec part952 i (by omega) (by omega)
        · exact scoreRows_spec part956 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
