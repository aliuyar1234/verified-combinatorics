import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part6080 : scoreRows 6080 4 = true := by decide +kernel
private theorem part6084 : scoreRows 6084 4 = true := by decide +kernel
private theorem part6088 : scoreRows 6088 4 = true := by decide +kernel
private theorem part6092 : scoreRows 6092 4 = true := by decide +kernel
private theorem part6096 : scoreRows 6096 4 = true := by decide +kernel
private theorem part6100 : scoreRows 6100 4 = true := by decide +kernel
private theorem part6104 : scoreRows 6104 4 = true := by decide +kernel
private theorem part6108 : scoreRows 6108 4 = true := by decide +kernel
private theorem part6112 : scoreRows 6112 4 = true := by decide +kernel
private theorem part6116 : scoreRows 6116 4 = true := by decide +kernel
private theorem part6120 : scoreRows 6120 4 = true := by decide +kernel
private theorem part6124 : scoreRows 6124 4 = true := by decide +kernel
private theorem part6128 : scoreRows 6128 4 = true := by decide +kernel
private theorem part6132 : scoreRows 6132 4 = true := by decide +kernel
private theorem part6136 : scoreRows 6136 4 = true := by decide +kernel
private theorem part6140 : scoreRows 6140 4 = true := by decide +kernel
theorem negativeFrom6080 (i : Nat) (lo : 6080 ≤ i) (hi : i < 6144) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h6112 : i < 6112
  · by_cases h6096 : i < 6096
    · by_cases h6088 : i < 6088
      · by_cases h6084 : i < 6084
        · exact scoreRows_spec part6080 i (by omega) (by omega)
        · exact scoreRows_spec part6084 i (by omega) (by omega)
      · by_cases h6092 : i < 6092
        · exact scoreRows_spec part6088 i (by omega) (by omega)
        · exact scoreRows_spec part6092 i (by omega) (by omega)
    · by_cases h6104 : i < 6104
      · by_cases h6100 : i < 6100
        · exact scoreRows_spec part6096 i (by omega) (by omega)
        · exact scoreRows_spec part6100 i (by omega) (by omega)
      · by_cases h6108 : i < 6108
        · exact scoreRows_spec part6104 i (by omega) (by omega)
        · exact scoreRows_spec part6108 i (by omega) (by omega)
  · by_cases h6128 : i < 6128
    · by_cases h6120 : i < 6120
      · by_cases h6116 : i < 6116
        · exact scoreRows_spec part6112 i (by omega) (by omega)
        · exact scoreRows_spec part6116 i (by omega) (by omega)
      · by_cases h6124 : i < 6124
        · exact scoreRows_spec part6120 i (by omega) (by omega)
        · exact scoreRows_spec part6124 i (by omega) (by omega)
    · by_cases h6136 : i < 6136
      · by_cases h6132 : i < 6132
        · exact scoreRows_spec part6128 i (by omega) (by omega)
        · exact scoreRows_spec part6132 i (by omega) (by omega)
      · by_cases h6140 : i < 6140
        · exact scoreRows_spec part6136 i (by omega) (by omega)
        · exact scoreRows_spec part6140 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
