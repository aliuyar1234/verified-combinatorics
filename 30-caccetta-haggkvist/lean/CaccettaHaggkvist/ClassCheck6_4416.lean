import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part4416 : scoreRows 4416 4 = true := by decide +kernel
private theorem part4420 : scoreRows 4420 4 = true := by decide +kernel
private theorem part4424 : scoreRows 4424 4 = true := by decide +kernel
private theorem part4428 : scoreRows 4428 4 = true := by decide +kernel
private theorem part4432 : scoreRows 4432 4 = true := by decide +kernel
private theorem part4436 : scoreRows 4436 4 = true := by decide +kernel
private theorem part4440 : scoreRows 4440 4 = true := by decide +kernel
private theorem part4444 : scoreRows 4444 4 = true := by decide +kernel
private theorem part4448 : scoreRows 4448 4 = true := by decide +kernel
private theorem part4452 : scoreRows 4452 4 = true := by decide +kernel
private theorem part4456 : scoreRows 4456 4 = true := by decide +kernel
private theorem part4460 : scoreRows 4460 4 = true := by decide +kernel
private theorem part4464 : scoreRows 4464 4 = true := by decide +kernel
private theorem part4468 : scoreRows 4468 4 = true := by decide +kernel
private theorem part4472 : scoreRows 4472 4 = true := by decide +kernel
private theorem part4476 : scoreRows 4476 4 = true := by decide +kernel
theorem negativeFrom4416 (i : Nat) (lo : 4416 ≤ i) (hi : i < 4480) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h4448 : i < 4448
  · by_cases h4432 : i < 4432
    · by_cases h4424 : i < 4424
      · by_cases h4420 : i < 4420
        · exact scoreRows_spec part4416 i (by omega) (by omega)
        · exact scoreRows_spec part4420 i (by omega) (by omega)
      · by_cases h4428 : i < 4428
        · exact scoreRows_spec part4424 i (by omega) (by omega)
        · exact scoreRows_spec part4428 i (by omega) (by omega)
    · by_cases h4440 : i < 4440
      · by_cases h4436 : i < 4436
        · exact scoreRows_spec part4432 i (by omega) (by omega)
        · exact scoreRows_spec part4436 i (by omega) (by omega)
      · by_cases h4444 : i < 4444
        · exact scoreRows_spec part4440 i (by omega) (by omega)
        · exact scoreRows_spec part4444 i (by omega) (by omega)
  · by_cases h4464 : i < 4464
    · by_cases h4456 : i < 4456
      · by_cases h4452 : i < 4452
        · exact scoreRows_spec part4448 i (by omega) (by omega)
        · exact scoreRows_spec part4452 i (by omega) (by omega)
      · by_cases h4460 : i < 4460
        · exact scoreRows_spec part4456 i (by omega) (by omega)
        · exact scoreRows_spec part4460 i (by omega) (by omega)
    · by_cases h4472 : i < 4472
      · by_cases h4468 : i < 4468
        · exact scoreRows_spec part4464 i (by omega) (by omega)
        · exact scoreRows_spec part4468 i (by omega) (by omega)
      · by_cases h4476 : i < 4476
        · exact scoreRows_spec part4472 i (by omega) (by omega)
        · exact scoreRows_spec part4476 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
