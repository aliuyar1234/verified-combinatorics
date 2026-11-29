import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part4864 : scoreRows 4864 4 = true := by decide +kernel
private theorem part4868 : scoreRows 4868 4 = true := by decide +kernel
private theorem part4872 : scoreRows 4872 4 = true := by decide +kernel
private theorem part4876 : scoreRows 4876 4 = true := by decide +kernel
private theorem part4880 : scoreRows 4880 4 = true := by decide +kernel
private theorem part4884 : scoreRows 4884 4 = true := by decide +kernel
private theorem part4888 : scoreRows 4888 4 = true := by decide +kernel
private theorem part4892 : scoreRows 4892 4 = true := by decide +kernel
private theorem part4896 : scoreRows 4896 4 = true := by decide +kernel
private theorem part4900 : scoreRows 4900 4 = true := by decide +kernel
private theorem part4904 : scoreRows 4904 4 = true := by decide +kernel
private theorem part4908 : scoreRows 4908 4 = true := by decide +kernel
private theorem part4912 : scoreRows 4912 4 = true := by decide +kernel
private theorem part4916 : scoreRows 4916 4 = true := by decide +kernel
private theorem part4920 : scoreRows 4920 4 = true := by decide +kernel
private theorem part4924 : scoreRows 4924 4 = true := by decide +kernel
theorem negativeFrom4864 (i : Nat) (lo : 4864 ≤ i) (hi : i < 4928) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h4896 : i < 4896
  · by_cases h4880 : i < 4880
    · by_cases h4872 : i < 4872
      · by_cases h4868 : i < 4868
        · exact scoreRows_spec part4864 i (by omega) (by omega)
        · exact scoreRows_spec part4868 i (by omega) (by omega)
      · by_cases h4876 : i < 4876
        · exact scoreRows_spec part4872 i (by omega) (by omega)
        · exact scoreRows_spec part4876 i (by omega) (by omega)
    · by_cases h4888 : i < 4888
      · by_cases h4884 : i < 4884
        · exact scoreRows_spec part4880 i (by omega) (by omega)
        · exact scoreRows_spec part4884 i (by omega) (by omega)
      · by_cases h4892 : i < 4892
        · exact scoreRows_spec part4888 i (by omega) (by omega)
        · exact scoreRows_spec part4892 i (by omega) (by omega)
  · by_cases h4912 : i < 4912
    · by_cases h4904 : i < 4904
      · by_cases h4900 : i < 4900
        · exact scoreRows_spec part4896 i (by omega) (by omega)
        · exact scoreRows_spec part4900 i (by omega) (by omega)
      · by_cases h4908 : i < 4908
        · exact scoreRows_spec part4904 i (by omega) (by omega)
        · exact scoreRows_spec part4908 i (by omega) (by omega)
    · by_cases h4920 : i < 4920
      · by_cases h4916 : i < 4916
        · exact scoreRows_spec part4912 i (by omega) (by omega)
        · exact scoreRows_spec part4916 i (by omega) (by omega)
      · by_cases h4924 : i < 4924
        · exact scoreRows_spec part4920 i (by omega) (by omega)
        · exact scoreRows_spec part4924 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
