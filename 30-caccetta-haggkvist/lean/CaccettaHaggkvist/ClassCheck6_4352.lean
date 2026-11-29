import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part4352 : scoreRows 4352 4 = true := by decide +kernel
private theorem part4356 : scoreRows 4356 4 = true := by decide +kernel
private theorem part4360 : scoreRows 4360 4 = true := by decide +kernel
private theorem part4364 : scoreRows 4364 4 = true := by decide +kernel
private theorem part4368 : scoreRows 4368 4 = true := by decide +kernel
private theorem part4372 : scoreRows 4372 4 = true := by decide +kernel
private theorem part4376 : scoreRows 4376 4 = true := by decide +kernel
private theorem part4380 : scoreRows 4380 4 = true := by decide +kernel
private theorem part4384 : scoreRows 4384 4 = true := by decide +kernel
private theorem part4388 : scoreRows 4388 4 = true := by decide +kernel
private theorem part4392 : scoreRows 4392 4 = true := by decide +kernel
private theorem part4396 : scoreRows 4396 4 = true := by decide +kernel
private theorem part4400 : scoreRows 4400 4 = true := by decide +kernel
private theorem part4404 : scoreRows 4404 4 = true := by decide +kernel
private theorem part4408 : scoreRows 4408 4 = true := by decide +kernel
private theorem part4412 : scoreRows 4412 4 = true := by decide +kernel
theorem negativeFrom4352 (i : Nat) (lo : 4352 ≤ i) (hi : i < 4416) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h4384 : i < 4384
  · by_cases h4368 : i < 4368
    · by_cases h4360 : i < 4360
      · by_cases h4356 : i < 4356
        · exact scoreRows_spec part4352 i (by omega) (by omega)
        · exact scoreRows_spec part4356 i (by omega) (by omega)
      · by_cases h4364 : i < 4364
        · exact scoreRows_spec part4360 i (by omega) (by omega)
        · exact scoreRows_spec part4364 i (by omega) (by omega)
    · by_cases h4376 : i < 4376
      · by_cases h4372 : i < 4372
        · exact scoreRows_spec part4368 i (by omega) (by omega)
        · exact scoreRows_spec part4372 i (by omega) (by omega)
      · by_cases h4380 : i < 4380
        · exact scoreRows_spec part4376 i (by omega) (by omega)
        · exact scoreRows_spec part4380 i (by omega) (by omega)
  · by_cases h4400 : i < 4400
    · by_cases h4392 : i < 4392
      · by_cases h4388 : i < 4388
        · exact scoreRows_spec part4384 i (by omega) (by omega)
        · exact scoreRows_spec part4388 i (by omega) (by omega)
      · by_cases h4396 : i < 4396
        · exact scoreRows_spec part4392 i (by omega) (by omega)
        · exact scoreRows_spec part4396 i (by omega) (by omega)
    · by_cases h4408 : i < 4408
      · by_cases h4404 : i < 4404
        · exact scoreRows_spec part4400 i (by omega) (by omega)
        · exact scoreRows_spec part4404 i (by omega) (by omega)
      · by_cases h4412 : i < 4412
        · exact scoreRows_spec part4408 i (by omega) (by omega)
        · exact scoreRows_spec part4412 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
