import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part4096 : scoreRows 4096 4 = true := by decide +kernel
private theorem part4100 : scoreRows 4100 4 = true := by decide +kernel
private theorem part4104 : scoreRows 4104 4 = true := by decide +kernel
private theorem part4108 : scoreRows 4108 4 = true := by decide +kernel
private theorem part4112 : scoreRows 4112 4 = true := by decide +kernel
private theorem part4116 : scoreRows 4116 4 = true := by decide +kernel
private theorem part4120 : scoreRows 4120 4 = true := by decide +kernel
private theorem part4124 : scoreRows 4124 4 = true := by decide +kernel
private theorem part4128 : scoreRows 4128 4 = true := by decide +kernel
private theorem part4132 : scoreRows 4132 4 = true := by decide +kernel
private theorem part4136 : scoreRows 4136 4 = true := by decide +kernel
private theorem part4140 : scoreRows 4140 4 = true := by decide +kernel
private theorem part4144 : scoreRows 4144 4 = true := by decide +kernel
private theorem part4148 : scoreRows 4148 4 = true := by decide +kernel
private theorem part4152 : scoreRows 4152 4 = true := by decide +kernel
private theorem part4156 : scoreRows 4156 4 = true := by decide +kernel
theorem negativeFrom4096 (i : Nat) (lo : 4096 ≤ i) (hi : i < 4160) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h4128 : i < 4128
  · by_cases h4112 : i < 4112
    · by_cases h4104 : i < 4104
      · by_cases h4100 : i < 4100
        · exact scoreRows_spec part4096 i (by omega) (by omega)
        · exact scoreRows_spec part4100 i (by omega) (by omega)
      · by_cases h4108 : i < 4108
        · exact scoreRows_spec part4104 i (by omega) (by omega)
        · exact scoreRows_spec part4108 i (by omega) (by omega)
    · by_cases h4120 : i < 4120
      · by_cases h4116 : i < 4116
        · exact scoreRows_spec part4112 i (by omega) (by omega)
        · exact scoreRows_spec part4116 i (by omega) (by omega)
      · by_cases h4124 : i < 4124
        · exact scoreRows_spec part4120 i (by omega) (by omega)
        · exact scoreRows_spec part4124 i (by omega) (by omega)
  · by_cases h4144 : i < 4144
    · by_cases h4136 : i < 4136
      · by_cases h4132 : i < 4132
        · exact scoreRows_spec part4128 i (by omega) (by omega)
        · exact scoreRows_spec part4132 i (by omega) (by omega)
      · by_cases h4140 : i < 4140
        · exact scoreRows_spec part4136 i (by omega) (by omega)
        · exact scoreRows_spec part4140 i (by omega) (by omega)
    · by_cases h4152 : i < 4152
      · by_cases h4148 : i < 4148
        · exact scoreRows_spec part4144 i (by omega) (by omega)
        · exact scoreRows_spec part4148 i (by omega) (by omega)
      · by_cases h4156 : i < 4156
        · exact scoreRows_spec part4152 i (by omega) (by omega)
        · exact scoreRows_spec part4156 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
