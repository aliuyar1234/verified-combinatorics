import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part3072 : scoreRows 3072 4 = true := by decide +kernel
private theorem part3076 : scoreRows 3076 4 = true := by decide +kernel
private theorem part3080 : scoreRows 3080 4 = true := by decide +kernel
private theorem part3084 : scoreRows 3084 4 = true := by decide +kernel
private theorem part3088 : scoreRows 3088 4 = true := by decide +kernel
private theorem part3092 : scoreRows 3092 4 = true := by decide +kernel
private theorem part3096 : scoreRows 3096 4 = true := by decide +kernel
private theorem part3100 : scoreRows 3100 4 = true := by decide +kernel
private theorem part3104 : scoreRows 3104 4 = true := by decide +kernel
private theorem part3108 : scoreRows 3108 4 = true := by decide +kernel
private theorem part3112 : scoreRows 3112 4 = true := by decide +kernel
private theorem part3116 : scoreRows 3116 4 = true := by decide +kernel
private theorem part3120 : scoreRows 3120 4 = true := by decide +kernel
private theorem part3124 : scoreRows 3124 4 = true := by decide +kernel
private theorem part3128 : scoreRows 3128 4 = true := by decide +kernel
private theorem part3132 : scoreRows 3132 4 = true := by decide +kernel
theorem negativeFrom3072 (i : Nat) (lo : 3072 ≤ i) (hi : i < 3136) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h3104 : i < 3104
  · by_cases h3088 : i < 3088
    · by_cases h3080 : i < 3080
      · by_cases h3076 : i < 3076
        · exact scoreRows_spec part3072 i (by omega) (by omega)
        · exact scoreRows_spec part3076 i (by omega) (by omega)
      · by_cases h3084 : i < 3084
        · exact scoreRows_spec part3080 i (by omega) (by omega)
        · exact scoreRows_spec part3084 i (by omega) (by omega)
    · by_cases h3096 : i < 3096
      · by_cases h3092 : i < 3092
        · exact scoreRows_spec part3088 i (by omega) (by omega)
        · exact scoreRows_spec part3092 i (by omega) (by omega)
      · by_cases h3100 : i < 3100
        · exact scoreRows_spec part3096 i (by omega) (by omega)
        · exact scoreRows_spec part3100 i (by omega) (by omega)
  · by_cases h3120 : i < 3120
    · by_cases h3112 : i < 3112
      · by_cases h3108 : i < 3108
        · exact scoreRows_spec part3104 i (by omega) (by omega)
        · exact scoreRows_spec part3108 i (by omega) (by omega)
      · by_cases h3116 : i < 3116
        · exact scoreRows_spec part3112 i (by omega) (by omega)
        · exact scoreRows_spec part3116 i (by omega) (by omega)
    · by_cases h3128 : i < 3128
      · by_cases h3124 : i < 3124
        · exact scoreRows_spec part3120 i (by omega) (by omega)
        · exact scoreRows_spec part3124 i (by omega) (by omega)
      · by_cases h3132 : i < 3132
        · exact scoreRows_spec part3128 i (by omega) (by omega)
        · exact scoreRows_spec part3132 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
