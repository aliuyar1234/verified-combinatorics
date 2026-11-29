import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part4032 : scoreRows 4032 4 = true := by decide +kernel
private theorem part4036 : scoreRows 4036 4 = true := by decide +kernel
private theorem part4040 : scoreRows 4040 4 = true := by decide +kernel
private theorem part4044 : scoreRows 4044 4 = true := by decide +kernel
private theorem part4048 : scoreRows 4048 4 = true := by decide +kernel
private theorem part4052 : scoreRows 4052 4 = true := by decide +kernel
private theorem part4056 : scoreRows 4056 4 = true := by decide +kernel
private theorem part4060 : scoreRows 4060 4 = true := by decide +kernel
private theorem part4064 : scoreRows 4064 4 = true := by decide +kernel
private theorem part4068 : scoreRows 4068 4 = true := by decide +kernel
private theorem part4072 : scoreRows 4072 4 = true := by decide +kernel
private theorem part4076 : scoreRows 4076 4 = true := by decide +kernel
private theorem part4080 : scoreRows 4080 4 = true := by decide +kernel
private theorem part4084 : scoreRows 4084 4 = true := by decide +kernel
private theorem part4088 : scoreRows 4088 4 = true := by decide +kernel
private theorem part4092 : scoreRows 4092 4 = true := by decide +kernel
theorem negativeFrom4032 (i : Nat) (lo : 4032 ≤ i) (hi : i < 4096) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h4064 : i < 4064
  · by_cases h4048 : i < 4048
    · by_cases h4040 : i < 4040
      · by_cases h4036 : i < 4036
        · exact scoreRows_spec part4032 i (by omega) (by omega)
        · exact scoreRows_spec part4036 i (by omega) (by omega)
      · by_cases h4044 : i < 4044
        · exact scoreRows_spec part4040 i (by omega) (by omega)
        · exact scoreRows_spec part4044 i (by omega) (by omega)
    · by_cases h4056 : i < 4056
      · by_cases h4052 : i < 4052
        · exact scoreRows_spec part4048 i (by omega) (by omega)
        · exact scoreRows_spec part4052 i (by omega) (by omega)
      · by_cases h4060 : i < 4060
        · exact scoreRows_spec part4056 i (by omega) (by omega)
        · exact scoreRows_spec part4060 i (by omega) (by omega)
  · by_cases h4080 : i < 4080
    · by_cases h4072 : i < 4072
      · by_cases h4068 : i < 4068
        · exact scoreRows_spec part4064 i (by omega) (by omega)
        · exact scoreRows_spec part4068 i (by omega) (by omega)
      · by_cases h4076 : i < 4076
        · exact scoreRows_spec part4072 i (by omega) (by omega)
        · exact scoreRows_spec part4076 i (by omega) (by omega)
    · by_cases h4088 : i < 4088
      · by_cases h4084 : i < 4084
        · exact scoreRows_spec part4080 i (by omega) (by omega)
        · exact scoreRows_spec part4084 i (by omega) (by omega)
      · by_cases h4092 : i < 4092
        · exact scoreRows_spec part4088 i (by omega) (by omega)
        · exact scoreRows_spec part4092 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
