import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part5184 : scoreRows 5184 4 = true := by decide +kernel
private theorem part5188 : scoreRows 5188 4 = true := by decide +kernel
private theorem part5192 : scoreRows 5192 4 = true := by decide +kernel
private theorem part5196 : scoreRows 5196 4 = true := by decide +kernel
private theorem part5200 : scoreRows 5200 4 = true := by decide +kernel
private theorem part5204 : scoreRows 5204 4 = true := by decide +kernel
private theorem part5208 : scoreRows 5208 4 = true := by decide +kernel
private theorem part5212 : scoreRows 5212 4 = true := by decide +kernel
private theorem part5216 : scoreRows 5216 4 = true := by decide +kernel
private theorem part5220 : scoreRows 5220 4 = true := by decide +kernel
private theorem part5224 : scoreRows 5224 4 = true := by decide +kernel
private theorem part5228 : scoreRows 5228 4 = true := by decide +kernel
private theorem part5232 : scoreRows 5232 4 = true := by decide +kernel
private theorem part5236 : scoreRows 5236 4 = true := by decide +kernel
private theorem part5240 : scoreRows 5240 4 = true := by decide +kernel
private theorem part5244 : scoreRows 5244 4 = true := by decide +kernel
theorem negativeFrom5184 (i : Nat) (lo : 5184 ≤ i) (hi : i < 5248) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h5216 : i < 5216
  · by_cases h5200 : i < 5200
    · by_cases h5192 : i < 5192
      · by_cases h5188 : i < 5188
        · exact scoreRows_spec part5184 i (by omega) (by omega)
        · exact scoreRows_spec part5188 i (by omega) (by omega)
      · by_cases h5196 : i < 5196
        · exact scoreRows_spec part5192 i (by omega) (by omega)
        · exact scoreRows_spec part5196 i (by omega) (by omega)
    · by_cases h5208 : i < 5208
      · by_cases h5204 : i < 5204
        · exact scoreRows_spec part5200 i (by omega) (by omega)
        · exact scoreRows_spec part5204 i (by omega) (by omega)
      · by_cases h5212 : i < 5212
        · exact scoreRows_spec part5208 i (by omega) (by omega)
        · exact scoreRows_spec part5212 i (by omega) (by omega)
  · by_cases h5232 : i < 5232
    · by_cases h5224 : i < 5224
      · by_cases h5220 : i < 5220
        · exact scoreRows_spec part5216 i (by omega) (by omega)
        · exact scoreRows_spec part5220 i (by omega) (by omega)
      · by_cases h5228 : i < 5228
        · exact scoreRows_spec part5224 i (by omega) (by omega)
        · exact scoreRows_spec part5228 i (by omega) (by omega)
    · by_cases h5240 : i < 5240
      · by_cases h5236 : i < 5236
        · exact scoreRows_spec part5232 i (by omega) (by omega)
        · exact scoreRows_spec part5236 i (by omega) (by omega)
      · by_cases h5244 : i < 5244
        · exact scoreRows_spec part5240 i (by omega) (by omega)
        · exact scoreRows_spec part5244 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
