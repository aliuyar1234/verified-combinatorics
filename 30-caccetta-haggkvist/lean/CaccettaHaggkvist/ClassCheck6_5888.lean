import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part5888 : scoreRows 5888 4 = true := by decide +kernel
private theorem part5892 : scoreRows 5892 4 = true := by decide +kernel
private theorem part5896 : scoreRows 5896 4 = true := by decide +kernel
private theorem part5900 : scoreRows 5900 4 = true := by decide +kernel
private theorem part5904 : scoreRows 5904 4 = true := by decide +kernel
private theorem part5908 : scoreRows 5908 4 = true := by decide +kernel
private theorem part5912 : scoreRows 5912 4 = true := by decide +kernel
private theorem part5916 : scoreRows 5916 4 = true := by decide +kernel
private theorem part5920 : scoreRows 5920 4 = true := by decide +kernel
private theorem part5924 : scoreRows 5924 4 = true := by decide +kernel
private theorem part5928 : scoreRows 5928 4 = true := by decide +kernel
private theorem part5932 : scoreRows 5932 4 = true := by decide +kernel
private theorem part5936 : scoreRows 5936 4 = true := by decide +kernel
private theorem part5940 : scoreRows 5940 4 = true := by decide +kernel
private theorem part5944 : scoreRows 5944 4 = true := by decide +kernel
private theorem part5948 : scoreRows 5948 4 = true := by decide +kernel
theorem negativeFrom5888 (i : Nat) (lo : 5888 ≤ i) (hi : i < 5952) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h5920 : i < 5920
  · by_cases h5904 : i < 5904
    · by_cases h5896 : i < 5896
      · by_cases h5892 : i < 5892
        · exact scoreRows_spec part5888 i (by omega) (by omega)
        · exact scoreRows_spec part5892 i (by omega) (by omega)
      · by_cases h5900 : i < 5900
        · exact scoreRows_spec part5896 i (by omega) (by omega)
        · exact scoreRows_spec part5900 i (by omega) (by omega)
    · by_cases h5912 : i < 5912
      · by_cases h5908 : i < 5908
        · exact scoreRows_spec part5904 i (by omega) (by omega)
        · exact scoreRows_spec part5908 i (by omega) (by omega)
      · by_cases h5916 : i < 5916
        · exact scoreRows_spec part5912 i (by omega) (by omega)
        · exact scoreRows_spec part5916 i (by omega) (by omega)
  · by_cases h5936 : i < 5936
    · by_cases h5928 : i < 5928
      · by_cases h5924 : i < 5924
        · exact scoreRows_spec part5920 i (by omega) (by omega)
        · exact scoreRows_spec part5924 i (by omega) (by omega)
      · by_cases h5932 : i < 5932
        · exact scoreRows_spec part5928 i (by omega) (by omega)
        · exact scoreRows_spec part5932 i (by omega) (by omega)
    · by_cases h5944 : i < 5944
      · by_cases h5940 : i < 5940
        · exact scoreRows_spec part5936 i (by omega) (by omega)
        · exact scoreRows_spec part5940 i (by omega) (by omega)
      · by_cases h5948 : i < 5948
        · exact scoreRows_spec part5944 i (by omega) (by omega)
        · exact scoreRows_spec part5948 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
