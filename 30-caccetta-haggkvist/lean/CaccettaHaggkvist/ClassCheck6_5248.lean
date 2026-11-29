import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part5248 : scoreRows 5248 4 = true := by decide +kernel
private theorem part5252 : scoreRows 5252 4 = true := by decide +kernel
private theorem part5256 : scoreRows 5256 4 = true := by decide +kernel
private theorem part5260 : scoreRows 5260 4 = true := by decide +kernel
private theorem part5264 : scoreRows 5264 4 = true := by decide +kernel
private theorem part5268 : scoreRows 5268 4 = true := by decide +kernel
private theorem part5272 : scoreRows 5272 4 = true := by decide +kernel
private theorem part5276 : scoreRows 5276 4 = true := by decide +kernel
private theorem part5280 : scoreRows 5280 4 = true := by decide +kernel
private theorem part5284 : scoreRows 5284 4 = true := by decide +kernel
private theorem part5288 : scoreRows 5288 4 = true := by decide +kernel
private theorem part5292 : scoreRows 5292 4 = true := by decide +kernel
private theorem part5296 : scoreRows 5296 4 = true := by decide +kernel
private theorem part5300 : scoreRows 5300 4 = true := by decide +kernel
private theorem part5304 : scoreRows 5304 4 = true := by decide +kernel
private theorem part5308 : scoreRows 5308 4 = true := by decide +kernel
theorem negativeFrom5248 (i : Nat) (lo : 5248 ≤ i) (hi : i < 5312) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h5280 : i < 5280
  · by_cases h5264 : i < 5264
    · by_cases h5256 : i < 5256
      · by_cases h5252 : i < 5252
        · exact scoreRows_spec part5248 i (by omega) (by omega)
        · exact scoreRows_spec part5252 i (by omega) (by omega)
      · by_cases h5260 : i < 5260
        · exact scoreRows_spec part5256 i (by omega) (by omega)
        · exact scoreRows_spec part5260 i (by omega) (by omega)
    · by_cases h5272 : i < 5272
      · by_cases h5268 : i < 5268
        · exact scoreRows_spec part5264 i (by omega) (by omega)
        · exact scoreRows_spec part5268 i (by omega) (by omega)
      · by_cases h5276 : i < 5276
        · exact scoreRows_spec part5272 i (by omega) (by omega)
        · exact scoreRows_spec part5276 i (by omega) (by omega)
  · by_cases h5296 : i < 5296
    · by_cases h5288 : i < 5288
      · by_cases h5284 : i < 5284
        · exact scoreRows_spec part5280 i (by omega) (by omega)
        · exact scoreRows_spec part5284 i (by omega) (by omega)
      · by_cases h5292 : i < 5292
        · exact scoreRows_spec part5288 i (by omega) (by omega)
        · exact scoreRows_spec part5292 i (by omega) (by omega)
    · by_cases h5304 : i < 5304
      · by_cases h5300 : i < 5300
        · exact scoreRows_spec part5296 i (by omega) (by omega)
        · exact scoreRows_spec part5300 i (by omega) (by omega)
      · by_cases h5308 : i < 5308
        · exact scoreRows_spec part5304 i (by omega) (by omega)
        · exact scoreRows_spec part5308 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
