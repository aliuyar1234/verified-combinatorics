import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part4928 : scoreRows 4928 4 = true := by decide +kernel
private theorem part4932 : scoreRows 4932 4 = true := by decide +kernel
private theorem part4936 : scoreRows 4936 4 = true := by decide +kernel
private theorem part4940 : scoreRows 4940 4 = true := by decide +kernel
private theorem part4944 : scoreRows 4944 4 = true := by decide +kernel
private theorem part4948 : scoreRows 4948 4 = true := by decide +kernel
private theorem part4952 : scoreRows 4952 4 = true := by decide +kernel
private theorem part4956 : scoreRows 4956 4 = true := by decide +kernel
private theorem part4960 : scoreRows 4960 4 = true := by decide +kernel
private theorem part4964 : scoreRows 4964 4 = true := by decide +kernel
private theorem part4968 : scoreRows 4968 4 = true := by decide +kernel
private theorem part4972 : scoreRows 4972 4 = true := by decide +kernel
private theorem part4976 : scoreRows 4976 4 = true := by decide +kernel
private theorem part4980 : scoreRows 4980 4 = true := by decide +kernel
private theorem part4984 : scoreRows 4984 4 = true := by decide +kernel
private theorem part4988 : scoreRows 4988 4 = true := by decide +kernel
theorem negativeFrom4928 (i : Nat) (lo : 4928 ≤ i) (hi : i < 4992) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h4960 : i < 4960
  · by_cases h4944 : i < 4944
    · by_cases h4936 : i < 4936
      · by_cases h4932 : i < 4932
        · exact scoreRows_spec part4928 i (by omega) (by omega)
        · exact scoreRows_spec part4932 i (by omega) (by omega)
      · by_cases h4940 : i < 4940
        · exact scoreRows_spec part4936 i (by omega) (by omega)
        · exact scoreRows_spec part4940 i (by omega) (by omega)
    · by_cases h4952 : i < 4952
      · by_cases h4948 : i < 4948
        · exact scoreRows_spec part4944 i (by omega) (by omega)
        · exact scoreRows_spec part4948 i (by omega) (by omega)
      · by_cases h4956 : i < 4956
        · exact scoreRows_spec part4952 i (by omega) (by omega)
        · exact scoreRows_spec part4956 i (by omega) (by omega)
  · by_cases h4976 : i < 4976
    · by_cases h4968 : i < 4968
      · by_cases h4964 : i < 4964
        · exact scoreRows_spec part4960 i (by omega) (by omega)
        · exact scoreRows_spec part4964 i (by omega) (by omega)
      · by_cases h4972 : i < 4972
        · exact scoreRows_spec part4968 i (by omega) (by omega)
        · exact scoreRows_spec part4972 i (by omega) (by omega)
    · by_cases h4984 : i < 4984
      · by_cases h4980 : i < 4980
        · exact scoreRows_spec part4976 i (by omega) (by omega)
        · exact scoreRows_spec part4980 i (by omega) (by omega)
      · by_cases h4988 : i < 4988
        · exact scoreRows_spec part4984 i (by omega) (by omega)
        · exact scoreRows_spec part4988 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
