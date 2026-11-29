import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part6336 : scoreRows 6336 4 = true := by decide +kernel
private theorem part6340 : scoreRows 6340 4 = true := by decide +kernel
private theorem part6344 : scoreRows 6344 4 = true := by decide +kernel
private theorem part6348 : scoreRows 6348 4 = true := by decide +kernel
private theorem part6352 : scoreRows 6352 4 = true := by decide +kernel
private theorem part6356 : scoreRows 6356 4 = true := by decide +kernel
private theorem part6360 : scoreRows 6360 4 = true := by decide +kernel
private theorem part6364 : scoreRows 6364 4 = true := by decide +kernel
private theorem part6368 : scoreRows 6368 4 = true := by decide +kernel
private theorem part6372 : scoreRows 6372 4 = true := by decide +kernel
private theorem part6376 : scoreRows 6376 4 = true := by decide +kernel
private theorem part6380 : scoreRows 6380 4 = true := by decide +kernel
private theorem part6384 : scoreRows 6384 4 = true := by decide +kernel
private theorem part6388 : scoreRows 6388 4 = true := by decide +kernel
private theorem part6392 : scoreRows 6392 4 = true := by decide +kernel
private theorem part6396 : scoreRows 6396 4 = true := by decide +kernel
theorem negativeFrom6336 (i : Nat) (lo : 6336 ≤ i) (hi : i < 6400) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h6368 : i < 6368
  · by_cases h6352 : i < 6352
    · by_cases h6344 : i < 6344
      · by_cases h6340 : i < 6340
        · exact scoreRows_spec part6336 i (by omega) (by omega)
        · exact scoreRows_spec part6340 i (by omega) (by omega)
      · by_cases h6348 : i < 6348
        · exact scoreRows_spec part6344 i (by omega) (by omega)
        · exact scoreRows_spec part6348 i (by omega) (by omega)
    · by_cases h6360 : i < 6360
      · by_cases h6356 : i < 6356
        · exact scoreRows_spec part6352 i (by omega) (by omega)
        · exact scoreRows_spec part6356 i (by omega) (by omega)
      · by_cases h6364 : i < 6364
        · exact scoreRows_spec part6360 i (by omega) (by omega)
        · exact scoreRows_spec part6364 i (by omega) (by omega)
  · by_cases h6384 : i < 6384
    · by_cases h6376 : i < 6376
      · by_cases h6372 : i < 6372
        · exact scoreRows_spec part6368 i (by omega) (by omega)
        · exact scoreRows_spec part6372 i (by omega) (by omega)
      · by_cases h6380 : i < 6380
        · exact scoreRows_spec part6376 i (by omega) (by omega)
        · exact scoreRows_spec part6380 i (by omega) (by omega)
    · by_cases h6392 : i < 6392
      · by_cases h6388 : i < 6388
        · exact scoreRows_spec part6384 i (by omega) (by omega)
        · exact scoreRows_spec part6388 i (by omega) (by omega)
      · by_cases h6396 : i < 6396
        · exact scoreRows_spec part6392 i (by omega) (by omega)
        · exact scoreRows_spec part6396 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
