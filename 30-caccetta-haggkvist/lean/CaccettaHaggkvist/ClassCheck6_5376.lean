import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part5376 : scoreRows 5376 4 = true := by decide +kernel
private theorem part5380 : scoreRows 5380 4 = true := by decide +kernel
private theorem part5384 : scoreRows 5384 4 = true := by decide +kernel
private theorem part5388 : scoreRows 5388 4 = true := by decide +kernel
private theorem part5392 : scoreRows 5392 4 = true := by decide +kernel
private theorem part5396 : scoreRows 5396 4 = true := by decide +kernel
private theorem part5400 : scoreRows 5400 4 = true := by decide +kernel
private theorem part5404 : scoreRows 5404 4 = true := by decide +kernel
private theorem part5408 : scoreRows 5408 4 = true := by decide +kernel
private theorem part5412 : scoreRows 5412 4 = true := by decide +kernel
private theorem part5416 : scoreRows 5416 4 = true := by decide +kernel
private theorem part5420 : scoreRows 5420 4 = true := by decide +kernel
private theorem part5424 : scoreRows 5424 4 = true := by decide +kernel
private theorem part5428 : scoreRows 5428 4 = true := by decide +kernel
private theorem part5432 : scoreRows 5432 4 = true := by decide +kernel
private theorem part5436 : scoreRows 5436 4 = true := by decide +kernel
theorem negativeFrom5376 (i : Nat) (lo : 5376 ≤ i) (hi : i < 5440) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h5408 : i < 5408
  · by_cases h5392 : i < 5392
    · by_cases h5384 : i < 5384
      · by_cases h5380 : i < 5380
        · exact scoreRows_spec part5376 i (by omega) (by omega)
        · exact scoreRows_spec part5380 i (by omega) (by omega)
      · by_cases h5388 : i < 5388
        · exact scoreRows_spec part5384 i (by omega) (by omega)
        · exact scoreRows_spec part5388 i (by omega) (by omega)
    · by_cases h5400 : i < 5400
      · by_cases h5396 : i < 5396
        · exact scoreRows_spec part5392 i (by omega) (by omega)
        · exact scoreRows_spec part5396 i (by omega) (by omega)
      · by_cases h5404 : i < 5404
        · exact scoreRows_spec part5400 i (by omega) (by omega)
        · exact scoreRows_spec part5404 i (by omega) (by omega)
  · by_cases h5424 : i < 5424
    · by_cases h5416 : i < 5416
      · by_cases h5412 : i < 5412
        · exact scoreRows_spec part5408 i (by omega) (by omega)
        · exact scoreRows_spec part5412 i (by omega) (by omega)
      · by_cases h5420 : i < 5420
        · exact scoreRows_spec part5416 i (by omega) (by omega)
        · exact scoreRows_spec part5420 i (by omega) (by omega)
    · by_cases h5432 : i < 5432
      · by_cases h5428 : i < 5428
        · exact scoreRows_spec part5424 i (by omega) (by omega)
        · exact scoreRows_spec part5428 i (by omega) (by omega)
      · by_cases h5436 : i < 5436
        · exact scoreRows_spec part5432 i (by omega) (by omega)
        · exact scoreRows_spec part5436 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
