import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part320 : scoreRows 320 4 = true := by decide +kernel
private theorem part324 : scoreRows 324 4 = true := by decide +kernel
private theorem part328 : scoreRows 328 4 = true := by decide +kernel
private theorem part332 : scoreRows 332 4 = true := by decide +kernel
private theorem part336 : scoreRows 336 4 = true := by decide +kernel
private theorem part340 : scoreRows 340 4 = true := by decide +kernel
private theorem part344 : scoreRows 344 4 = true := by decide +kernel
private theorem part348 : scoreRows 348 4 = true := by decide +kernel
private theorem part352 : scoreRows 352 4 = true := by decide +kernel
private theorem part356 : scoreRows 356 4 = true := by decide +kernel
private theorem part360 : scoreRows 360 4 = true := by decide +kernel
private theorem part364 : scoreRows 364 4 = true := by decide +kernel
private theorem part368 : scoreRows 368 4 = true := by decide +kernel
private theorem part372 : scoreRows 372 4 = true := by decide +kernel
private theorem part376 : scoreRows 376 4 = true := by decide +kernel
private theorem part380 : scoreRows 380 4 = true := by decide +kernel
theorem negativeFrom320 (i : Nat) (lo : 320 ≤ i) (hi : i < 384) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h352 : i < 352
  · by_cases h336 : i < 336
    · by_cases h328 : i < 328
      · by_cases h324 : i < 324
        · exact scoreRows_spec part320 i (by omega) (by omega)
        · exact scoreRows_spec part324 i (by omega) (by omega)
      · by_cases h332 : i < 332
        · exact scoreRows_spec part328 i (by omega) (by omega)
        · exact scoreRows_spec part332 i (by omega) (by omega)
    · by_cases h344 : i < 344
      · by_cases h340 : i < 340
        · exact scoreRows_spec part336 i (by omega) (by omega)
        · exact scoreRows_spec part340 i (by omega) (by omega)
      · by_cases h348 : i < 348
        · exact scoreRows_spec part344 i (by omega) (by omega)
        · exact scoreRows_spec part348 i (by omega) (by omega)
  · by_cases h368 : i < 368
    · by_cases h360 : i < 360
      · by_cases h356 : i < 356
        · exact scoreRows_spec part352 i (by omega) (by omega)
        · exact scoreRows_spec part356 i (by omega) (by omega)
      · by_cases h364 : i < 364
        · exact scoreRows_spec part360 i (by omega) (by omega)
        · exact scoreRows_spec part364 i (by omega) (by omega)
    · by_cases h376 : i < 376
      · by_cases h372 : i < 372
        · exact scoreRows_spec part368 i (by omega) (by omega)
        · exact scoreRows_spec part372 i (by omega) (by omega)
      · by_cases h380 : i < 380
        · exact scoreRows_spec part376 i (by omega) (by omega)
        · exact scoreRows_spec part380 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
