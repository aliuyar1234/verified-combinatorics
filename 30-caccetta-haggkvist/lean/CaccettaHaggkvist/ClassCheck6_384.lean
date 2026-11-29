import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part384 : scoreRows 384 4 = true := by decide +kernel
private theorem part388 : scoreRows 388 4 = true := by decide +kernel
private theorem part392 : scoreRows 392 4 = true := by decide +kernel
private theorem part396 : scoreRows 396 4 = true := by decide +kernel
private theorem part400 : scoreRows 400 4 = true := by decide +kernel
private theorem part404 : scoreRows 404 4 = true := by decide +kernel
private theorem part408 : scoreRows 408 4 = true := by decide +kernel
private theorem part412 : scoreRows 412 4 = true := by decide +kernel
private theorem part416 : scoreRows 416 4 = true := by decide +kernel
private theorem part420 : scoreRows 420 4 = true := by decide +kernel
private theorem part424 : scoreRows 424 4 = true := by decide +kernel
private theorem part428 : scoreRows 428 4 = true := by decide +kernel
private theorem part432 : scoreRows 432 4 = true := by decide +kernel
private theorem part436 : scoreRows 436 4 = true := by decide +kernel
private theorem part440 : scoreRows 440 4 = true := by decide +kernel
private theorem part444 : scoreRows 444 4 = true := by decide +kernel
theorem negativeFrom384 (i : Nat) (lo : 384 ≤ i) (hi : i < 448) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h416 : i < 416
  · by_cases h400 : i < 400
    · by_cases h392 : i < 392
      · by_cases h388 : i < 388
        · exact scoreRows_spec part384 i (by omega) (by omega)
        · exact scoreRows_spec part388 i (by omega) (by omega)
      · by_cases h396 : i < 396
        · exact scoreRows_spec part392 i (by omega) (by omega)
        · exact scoreRows_spec part396 i (by omega) (by omega)
    · by_cases h408 : i < 408
      · by_cases h404 : i < 404
        · exact scoreRows_spec part400 i (by omega) (by omega)
        · exact scoreRows_spec part404 i (by omega) (by omega)
      · by_cases h412 : i < 412
        · exact scoreRows_spec part408 i (by omega) (by omega)
        · exact scoreRows_spec part412 i (by omega) (by omega)
  · by_cases h432 : i < 432
    · by_cases h424 : i < 424
      · by_cases h420 : i < 420
        · exact scoreRows_spec part416 i (by omega) (by omega)
        · exact scoreRows_spec part420 i (by omega) (by omega)
      · by_cases h428 : i < 428
        · exact scoreRows_spec part424 i (by omega) (by omega)
        · exact scoreRows_spec part428 i (by omega) (by omega)
    · by_cases h440 : i < 440
      · by_cases h436 : i < 436
        · exact scoreRows_spec part432 i (by omega) (by omega)
        · exact scoreRows_spec part436 i (by omega) (by omega)
      · by_cases h444 : i < 444
        · exact scoreRows_spec part440 i (by omega) (by omega)
        · exact scoreRows_spec part444 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
