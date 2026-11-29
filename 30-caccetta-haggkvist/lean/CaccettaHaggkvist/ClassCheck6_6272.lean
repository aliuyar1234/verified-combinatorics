import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part6272 : scoreRows 6272 4 = true := by decide +kernel
private theorem part6276 : scoreRows 6276 4 = true := by decide +kernel
private theorem part6280 : scoreRows 6280 4 = true := by decide +kernel
private theorem part6284 : scoreRows 6284 4 = true := by decide +kernel
private theorem part6288 : scoreRows 6288 4 = true := by decide +kernel
private theorem part6292 : scoreRows 6292 4 = true := by decide +kernel
private theorem part6296 : scoreRows 6296 4 = true := by decide +kernel
private theorem part6300 : scoreRows 6300 4 = true := by decide +kernel
private theorem part6304 : scoreRows 6304 4 = true := by decide +kernel
private theorem part6308 : scoreRows 6308 4 = true := by decide +kernel
private theorem part6312 : scoreRows 6312 4 = true := by decide +kernel
private theorem part6316 : scoreRows 6316 4 = true := by decide +kernel
private theorem part6320 : scoreRows 6320 4 = true := by decide +kernel
private theorem part6324 : scoreRows 6324 4 = true := by decide +kernel
private theorem part6328 : scoreRows 6328 4 = true := by decide +kernel
private theorem part6332 : scoreRows 6332 4 = true := by decide +kernel
theorem negativeFrom6272 (i : Nat) (lo : 6272 ≤ i) (hi : i < 6336) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h6304 : i < 6304
  · by_cases h6288 : i < 6288
    · by_cases h6280 : i < 6280
      · by_cases h6276 : i < 6276
        · exact scoreRows_spec part6272 i (by omega) (by omega)
        · exact scoreRows_spec part6276 i (by omega) (by omega)
      · by_cases h6284 : i < 6284
        · exact scoreRows_spec part6280 i (by omega) (by omega)
        · exact scoreRows_spec part6284 i (by omega) (by omega)
    · by_cases h6296 : i < 6296
      · by_cases h6292 : i < 6292
        · exact scoreRows_spec part6288 i (by omega) (by omega)
        · exact scoreRows_spec part6292 i (by omega) (by omega)
      · by_cases h6300 : i < 6300
        · exact scoreRows_spec part6296 i (by omega) (by omega)
        · exact scoreRows_spec part6300 i (by omega) (by omega)
  · by_cases h6320 : i < 6320
    · by_cases h6312 : i < 6312
      · by_cases h6308 : i < 6308
        · exact scoreRows_spec part6304 i (by omega) (by omega)
        · exact scoreRows_spec part6308 i (by omega) (by omega)
      · by_cases h6316 : i < 6316
        · exact scoreRows_spec part6312 i (by omega) (by omega)
        · exact scoreRows_spec part6316 i (by omega) (by omega)
    · by_cases h6328 : i < 6328
      · by_cases h6324 : i < 6324
        · exact scoreRows_spec part6320 i (by omega) (by omega)
        · exact scoreRows_spec part6324 i (by omega) (by omega)
      · by_cases h6332 : i < 6332
        · exact scoreRows_spec part6328 i (by omega) (by omega)
        · exact scoreRows_spec part6332 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
