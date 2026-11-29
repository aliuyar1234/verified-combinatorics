import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part6400 : scoreRows 6400 4 = true := by decide +kernel
private theorem part6404 : scoreRows 6404 4 = true := by decide +kernel
private theorem part6408 : scoreRows 6408 4 = true := by decide +kernel
private theorem part6412 : scoreRows 6412 4 = true := by decide +kernel
private theorem part6416 : scoreRows 6416 4 = true := by decide +kernel
private theorem part6420 : scoreRows 6420 4 = true := by decide +kernel
private theorem part6424 : scoreRows 6424 4 = true := by decide +kernel
private theorem part6428 : scoreRows 6428 4 = true := by decide +kernel
private theorem part6432 : scoreRows 6432 4 = true := by decide +kernel
private theorem part6436 : scoreRows 6436 4 = true := by decide +kernel
private theorem part6440 : scoreRows 6440 4 = true := by decide +kernel
private theorem part6444 : scoreRows 6444 4 = true := by decide +kernel
private theorem part6448 : scoreRows 6448 4 = true := by decide +kernel
private theorem part6452 : scoreRows 6452 4 = true := by decide +kernel
private theorem part6456 : scoreRows 6456 4 = true := by decide +kernel
private theorem part6460 : scoreRows 6460 4 = true := by decide +kernel
theorem negativeFrom6400 (i : Nat) (lo : 6400 ≤ i) (hi : i < 6464) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h6432 : i < 6432
  · by_cases h6416 : i < 6416
    · by_cases h6408 : i < 6408
      · by_cases h6404 : i < 6404
        · exact scoreRows_spec part6400 i (by omega) (by omega)
        · exact scoreRows_spec part6404 i (by omega) (by omega)
      · by_cases h6412 : i < 6412
        · exact scoreRows_spec part6408 i (by omega) (by omega)
        · exact scoreRows_spec part6412 i (by omega) (by omega)
    · by_cases h6424 : i < 6424
      · by_cases h6420 : i < 6420
        · exact scoreRows_spec part6416 i (by omega) (by omega)
        · exact scoreRows_spec part6420 i (by omega) (by omega)
      · by_cases h6428 : i < 6428
        · exact scoreRows_spec part6424 i (by omega) (by omega)
        · exact scoreRows_spec part6428 i (by omega) (by omega)
  · by_cases h6448 : i < 6448
    · by_cases h6440 : i < 6440
      · by_cases h6436 : i < 6436
        · exact scoreRows_spec part6432 i (by omega) (by omega)
        · exact scoreRows_spec part6436 i (by omega) (by omega)
      · by_cases h6444 : i < 6444
        · exact scoreRows_spec part6440 i (by omega) (by omega)
        · exact scoreRows_spec part6444 i (by omega) (by omega)
    · by_cases h6456 : i < 6456
      · by_cases h6452 : i < 6452
        · exact scoreRows_spec part6448 i (by omega) (by omega)
        · exact scoreRows_spec part6452 i (by omega) (by omega)
      · by_cases h6460 : i < 6460
        · exact scoreRows_spec part6456 i (by omega) (by omega)
        · exact scoreRows_spec part6460 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
