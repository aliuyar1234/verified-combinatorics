import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part1344 : scoreRows 1344 4 = true := by decide +kernel
private theorem part1348 : scoreRows 1348 4 = true := by decide +kernel
private theorem part1352 : scoreRows 1352 4 = true := by decide +kernel
private theorem part1356 : scoreRows 1356 4 = true := by decide +kernel
private theorem part1360 : scoreRows 1360 4 = true := by decide +kernel
private theorem part1364 : scoreRows 1364 4 = true := by decide +kernel
private theorem part1368 : scoreRows 1368 4 = true := by decide +kernel
private theorem part1372 : scoreRows 1372 4 = true := by decide +kernel
private theorem part1376 : scoreRows 1376 4 = true := by decide +kernel
private theorem part1380 : scoreRows 1380 4 = true := by decide +kernel
private theorem part1384 : scoreRows 1384 4 = true := by decide +kernel
private theorem part1388 : scoreRows 1388 4 = true := by decide +kernel
private theorem part1392 : scoreRows 1392 4 = true := by decide +kernel
private theorem part1396 : scoreRows 1396 4 = true := by decide +kernel
private theorem part1400 : scoreRows 1400 4 = true := by decide +kernel
private theorem part1404 : scoreRows 1404 4 = true := by decide +kernel
theorem negativeFrom1344 (i : Nat) (lo : 1344 ≤ i) (hi : i < 1408) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h1376 : i < 1376
  · by_cases h1360 : i < 1360
    · by_cases h1352 : i < 1352
      · by_cases h1348 : i < 1348
        · exact scoreRows_spec part1344 i (by omega) (by omega)
        · exact scoreRows_spec part1348 i (by omega) (by omega)
      · by_cases h1356 : i < 1356
        · exact scoreRows_spec part1352 i (by omega) (by omega)
        · exact scoreRows_spec part1356 i (by omega) (by omega)
    · by_cases h1368 : i < 1368
      · by_cases h1364 : i < 1364
        · exact scoreRows_spec part1360 i (by omega) (by omega)
        · exact scoreRows_spec part1364 i (by omega) (by omega)
      · by_cases h1372 : i < 1372
        · exact scoreRows_spec part1368 i (by omega) (by omega)
        · exact scoreRows_spec part1372 i (by omega) (by omega)
  · by_cases h1392 : i < 1392
    · by_cases h1384 : i < 1384
      · by_cases h1380 : i < 1380
        · exact scoreRows_spec part1376 i (by omega) (by omega)
        · exact scoreRows_spec part1380 i (by omega) (by omega)
      · by_cases h1388 : i < 1388
        · exact scoreRows_spec part1384 i (by omega) (by omega)
        · exact scoreRows_spec part1388 i (by omega) (by omega)
    · by_cases h1400 : i < 1400
      · by_cases h1396 : i < 1396
        · exact scoreRows_spec part1392 i (by omega) (by omega)
        · exact scoreRows_spec part1396 i (by omega) (by omega)
      · by_cases h1404 : i < 1404
        · exact scoreRows_spec part1400 i (by omega) (by omega)
        · exact scoreRows_spec part1404 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
