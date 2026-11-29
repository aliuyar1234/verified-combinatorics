import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part4288 : scoreRows 4288 4 = true := by decide +kernel
private theorem part4292 : scoreRows 4292 4 = true := by decide +kernel
private theorem part4296 : scoreRows 4296 4 = true := by decide +kernel
private theorem part4300 : scoreRows 4300 4 = true := by decide +kernel
private theorem part4304 : scoreRows 4304 4 = true := by decide +kernel
private theorem part4308 : scoreRows 4308 4 = true := by decide +kernel
private theorem part4312 : scoreRows 4312 4 = true := by decide +kernel
private theorem part4316 : scoreRows 4316 4 = true := by decide +kernel
private theorem part4320 : scoreRows 4320 4 = true := by decide +kernel
private theorem part4324 : scoreRows 4324 4 = true := by decide +kernel
private theorem part4328 : scoreRows 4328 4 = true := by decide +kernel
private theorem part4332 : scoreRows 4332 4 = true := by decide +kernel
private theorem part4336 : scoreRows 4336 4 = true := by decide +kernel
private theorem part4340 : scoreRows 4340 4 = true := by decide +kernel
private theorem part4344 : scoreRows 4344 4 = true := by decide +kernel
private theorem part4348 : scoreRows 4348 4 = true := by decide +kernel
theorem negativeFrom4288 (i : Nat) (lo : 4288 ≤ i) (hi : i < 4352) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h4320 : i < 4320
  · by_cases h4304 : i < 4304
    · by_cases h4296 : i < 4296
      · by_cases h4292 : i < 4292
        · exact scoreRows_spec part4288 i (by omega) (by omega)
        · exact scoreRows_spec part4292 i (by omega) (by omega)
      · by_cases h4300 : i < 4300
        · exact scoreRows_spec part4296 i (by omega) (by omega)
        · exact scoreRows_spec part4300 i (by omega) (by omega)
    · by_cases h4312 : i < 4312
      · by_cases h4308 : i < 4308
        · exact scoreRows_spec part4304 i (by omega) (by omega)
        · exact scoreRows_spec part4308 i (by omega) (by omega)
      · by_cases h4316 : i < 4316
        · exact scoreRows_spec part4312 i (by omega) (by omega)
        · exact scoreRows_spec part4316 i (by omega) (by omega)
  · by_cases h4336 : i < 4336
    · by_cases h4328 : i < 4328
      · by_cases h4324 : i < 4324
        · exact scoreRows_spec part4320 i (by omega) (by omega)
        · exact scoreRows_spec part4324 i (by omega) (by omega)
      · by_cases h4332 : i < 4332
        · exact scoreRows_spec part4328 i (by omega) (by omega)
        · exact scoreRows_spec part4332 i (by omega) (by omega)
    · by_cases h4344 : i < 4344
      · by_cases h4340 : i < 4340
        · exact scoreRows_spec part4336 i (by omega) (by omega)
        · exact scoreRows_spec part4340 i (by omega) (by omega)
      · by_cases h4348 : i < 4348
        · exact scoreRows_spec part4344 i (by omega) (by omega)
        · exact scoreRows_spec part4348 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
