import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part5120 : scoreRows 5120 4 = true := by decide +kernel
private theorem part5124 : scoreRows 5124 4 = true := by decide +kernel
private theorem part5128 : scoreRows 5128 4 = true := by decide +kernel
private theorem part5132 : scoreRows 5132 4 = true := by decide +kernel
private theorem part5136 : scoreRows 5136 4 = true := by decide +kernel
private theorem part5140 : scoreRows 5140 4 = true := by decide +kernel
private theorem part5144 : scoreRows 5144 4 = true := by decide +kernel
private theorem part5148 : scoreRows 5148 4 = true := by decide +kernel
private theorem part5152 : scoreRows 5152 4 = true := by decide +kernel
private theorem part5156 : scoreRows 5156 4 = true := by decide +kernel
private theorem part5160 : scoreRows 5160 4 = true := by decide +kernel
private theorem part5164 : scoreRows 5164 4 = true := by decide +kernel
private theorem part5168 : scoreRows 5168 4 = true := by decide +kernel
private theorem part5172 : scoreRows 5172 4 = true := by decide +kernel
private theorem part5176 : scoreRows 5176 4 = true := by decide +kernel
private theorem part5180 : scoreRows 5180 4 = true := by decide +kernel
theorem negativeFrom5120 (i : Nat) (lo : 5120 ≤ i) (hi : i < 5184) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h5152 : i < 5152
  · by_cases h5136 : i < 5136
    · by_cases h5128 : i < 5128
      · by_cases h5124 : i < 5124
        · exact scoreRows_spec part5120 i (by omega) (by omega)
        · exact scoreRows_spec part5124 i (by omega) (by omega)
      · by_cases h5132 : i < 5132
        · exact scoreRows_spec part5128 i (by omega) (by omega)
        · exact scoreRows_spec part5132 i (by omega) (by omega)
    · by_cases h5144 : i < 5144
      · by_cases h5140 : i < 5140
        · exact scoreRows_spec part5136 i (by omega) (by omega)
        · exact scoreRows_spec part5140 i (by omega) (by omega)
      · by_cases h5148 : i < 5148
        · exact scoreRows_spec part5144 i (by omega) (by omega)
        · exact scoreRows_spec part5148 i (by omega) (by omega)
  · by_cases h5168 : i < 5168
    · by_cases h5160 : i < 5160
      · by_cases h5156 : i < 5156
        · exact scoreRows_spec part5152 i (by omega) (by omega)
        · exact scoreRows_spec part5156 i (by omega) (by omega)
      · by_cases h5164 : i < 5164
        · exact scoreRows_spec part5160 i (by omega) (by omega)
        · exact scoreRows_spec part5164 i (by omega) (by omega)
    · by_cases h5176 : i < 5176
      · by_cases h5172 : i < 5172
        · exact scoreRows_spec part5168 i (by omega) (by omega)
        · exact scoreRows_spec part5172 i (by omega) (by omega)
      · by_cases h5180 : i < 5180
        · exact scoreRows_spec part5176 i (by omega) (by omega)
        · exact scoreRows_spec part5180 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
