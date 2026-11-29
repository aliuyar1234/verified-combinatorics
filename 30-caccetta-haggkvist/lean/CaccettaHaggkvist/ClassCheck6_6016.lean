import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part6016 : scoreRows 6016 4 = true := by decide +kernel
private theorem part6020 : scoreRows 6020 4 = true := by decide +kernel
private theorem part6024 : scoreRows 6024 4 = true := by decide +kernel
private theorem part6028 : scoreRows 6028 4 = true := by decide +kernel
private theorem part6032 : scoreRows 6032 4 = true := by decide +kernel
private theorem part6036 : scoreRows 6036 4 = true := by decide +kernel
private theorem part6040 : scoreRows 6040 4 = true := by decide +kernel
private theorem part6044 : scoreRows 6044 4 = true := by decide +kernel
private theorem part6048 : scoreRows 6048 4 = true := by decide +kernel
private theorem part6052 : scoreRows 6052 4 = true := by decide +kernel
private theorem part6056 : scoreRows 6056 4 = true := by decide +kernel
private theorem part6060 : scoreRows 6060 4 = true := by decide +kernel
private theorem part6064 : scoreRows 6064 4 = true := by decide +kernel
private theorem part6068 : scoreRows 6068 4 = true := by decide +kernel
private theorem part6072 : scoreRows 6072 4 = true := by decide +kernel
private theorem part6076 : scoreRows 6076 4 = true := by decide +kernel
theorem negativeFrom6016 (i : Nat) (lo : 6016 ≤ i) (hi : i < 6080) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h6048 : i < 6048
  · by_cases h6032 : i < 6032
    · by_cases h6024 : i < 6024
      · by_cases h6020 : i < 6020
        · exact scoreRows_spec part6016 i (by omega) (by omega)
        · exact scoreRows_spec part6020 i (by omega) (by omega)
      · by_cases h6028 : i < 6028
        · exact scoreRows_spec part6024 i (by omega) (by omega)
        · exact scoreRows_spec part6028 i (by omega) (by omega)
    · by_cases h6040 : i < 6040
      · by_cases h6036 : i < 6036
        · exact scoreRows_spec part6032 i (by omega) (by omega)
        · exact scoreRows_spec part6036 i (by omega) (by omega)
      · by_cases h6044 : i < 6044
        · exact scoreRows_spec part6040 i (by omega) (by omega)
        · exact scoreRows_spec part6044 i (by omega) (by omega)
  · by_cases h6064 : i < 6064
    · by_cases h6056 : i < 6056
      · by_cases h6052 : i < 6052
        · exact scoreRows_spec part6048 i (by omega) (by omega)
        · exact scoreRows_spec part6052 i (by omega) (by omega)
      · by_cases h6060 : i < 6060
        · exact scoreRows_spec part6056 i (by omega) (by omega)
        · exact scoreRows_spec part6060 i (by omega) (by omega)
    · by_cases h6072 : i < 6072
      · by_cases h6068 : i < 6068
        · exact scoreRows_spec part6064 i (by omega) (by omega)
        · exact scoreRows_spec part6068 i (by omega) (by omega)
      · by_cases h6076 : i < 6076
        · exact scoreRows_spec part6072 i (by omega) (by omega)
        · exact scoreRows_spec part6076 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
