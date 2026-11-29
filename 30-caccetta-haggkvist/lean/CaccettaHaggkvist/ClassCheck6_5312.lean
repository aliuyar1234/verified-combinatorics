import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part5312 : scoreRows 5312 4 = true := by decide +kernel
private theorem part5316 : scoreRows 5316 4 = true := by decide +kernel
private theorem part5320 : scoreRows 5320 4 = true := by decide +kernel
private theorem part5324 : scoreRows 5324 4 = true := by decide +kernel
private theorem part5328 : scoreRows 5328 4 = true := by decide +kernel
private theorem part5332 : scoreRows 5332 4 = true := by decide +kernel
private theorem part5336 : scoreRows 5336 4 = true := by decide +kernel
private theorem part5340 : scoreRows 5340 4 = true := by decide +kernel
private theorem part5344 : scoreRows 5344 4 = true := by decide +kernel
private theorem part5348 : scoreRows 5348 4 = true := by decide +kernel
private theorem part5352 : scoreRows 5352 4 = true := by decide +kernel
private theorem part5356 : scoreRows 5356 4 = true := by decide +kernel
private theorem part5360 : scoreRows 5360 4 = true := by decide +kernel
private theorem part5364 : scoreRows 5364 4 = true := by decide +kernel
private theorem part5368 : scoreRows 5368 4 = true := by decide +kernel
private theorem part5372 : scoreRows 5372 4 = true := by decide +kernel
theorem negativeFrom5312 (i : Nat) (lo : 5312 ≤ i) (hi : i < 5376) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h5344 : i < 5344
  · by_cases h5328 : i < 5328
    · by_cases h5320 : i < 5320
      · by_cases h5316 : i < 5316
        · exact scoreRows_spec part5312 i (by omega) (by omega)
        · exact scoreRows_spec part5316 i (by omega) (by omega)
      · by_cases h5324 : i < 5324
        · exact scoreRows_spec part5320 i (by omega) (by omega)
        · exact scoreRows_spec part5324 i (by omega) (by omega)
    · by_cases h5336 : i < 5336
      · by_cases h5332 : i < 5332
        · exact scoreRows_spec part5328 i (by omega) (by omega)
        · exact scoreRows_spec part5332 i (by omega) (by omega)
      · by_cases h5340 : i < 5340
        · exact scoreRows_spec part5336 i (by omega) (by omega)
        · exact scoreRows_spec part5340 i (by omega) (by omega)
  · by_cases h5360 : i < 5360
    · by_cases h5352 : i < 5352
      · by_cases h5348 : i < 5348
        · exact scoreRows_spec part5344 i (by omega) (by omega)
        · exact scoreRows_spec part5348 i (by omega) (by omega)
      · by_cases h5356 : i < 5356
        · exact scoreRows_spec part5352 i (by omega) (by omega)
        · exact scoreRows_spec part5356 i (by omega) (by omega)
    · by_cases h5368 : i < 5368
      · by_cases h5364 : i < 5364
        · exact scoreRows_spec part5360 i (by omega) (by omega)
        · exact scoreRows_spec part5364 i (by omega) (by omega)
      · by_cases h5372 : i < 5372
        · exact scoreRows_spec part5368 i (by omega) (by omega)
        · exact scoreRows_spec part5372 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
