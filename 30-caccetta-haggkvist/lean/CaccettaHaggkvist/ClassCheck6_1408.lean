import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part1408 : scoreRows 1408 4 = true := by decide +kernel
private theorem part1412 : scoreRows 1412 4 = true := by decide +kernel
private theorem part1416 : scoreRows 1416 4 = true := by decide +kernel
private theorem part1420 : scoreRows 1420 4 = true := by decide +kernel
private theorem part1424 : scoreRows 1424 4 = true := by decide +kernel
private theorem part1428 : scoreRows 1428 4 = true := by decide +kernel
private theorem part1432 : scoreRows 1432 4 = true := by decide +kernel
private theorem part1436 : scoreRows 1436 4 = true := by decide +kernel
private theorem part1440 : scoreRows 1440 4 = true := by decide +kernel
private theorem part1444 : scoreRows 1444 4 = true := by decide +kernel
private theorem part1448 : scoreRows 1448 4 = true := by decide +kernel
private theorem part1452 : scoreRows 1452 4 = true := by decide +kernel
private theorem part1456 : scoreRows 1456 4 = true := by decide +kernel
private theorem part1460 : scoreRows 1460 4 = true := by decide +kernel
private theorem part1464 : scoreRows 1464 4 = true := by decide +kernel
private theorem part1468 : scoreRows 1468 4 = true := by decide +kernel
theorem negativeFrom1408 (i : Nat) (lo : 1408 ≤ i) (hi : i < 1472) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h1440 : i < 1440
  · by_cases h1424 : i < 1424
    · by_cases h1416 : i < 1416
      · by_cases h1412 : i < 1412
        · exact scoreRows_spec part1408 i (by omega) (by omega)
        · exact scoreRows_spec part1412 i (by omega) (by omega)
      · by_cases h1420 : i < 1420
        · exact scoreRows_spec part1416 i (by omega) (by omega)
        · exact scoreRows_spec part1420 i (by omega) (by omega)
    · by_cases h1432 : i < 1432
      · by_cases h1428 : i < 1428
        · exact scoreRows_spec part1424 i (by omega) (by omega)
        · exact scoreRows_spec part1428 i (by omega) (by omega)
      · by_cases h1436 : i < 1436
        · exact scoreRows_spec part1432 i (by omega) (by omega)
        · exact scoreRows_spec part1436 i (by omega) (by omega)
  · by_cases h1456 : i < 1456
    · by_cases h1448 : i < 1448
      · by_cases h1444 : i < 1444
        · exact scoreRows_spec part1440 i (by omega) (by omega)
        · exact scoreRows_spec part1444 i (by omega) (by omega)
      · by_cases h1452 : i < 1452
        · exact scoreRows_spec part1448 i (by omega) (by omega)
        · exact scoreRows_spec part1452 i (by omega) (by omega)
    · by_cases h1464 : i < 1464
      · by_cases h1460 : i < 1460
        · exact scoreRows_spec part1456 i (by omega) (by omega)
        · exact scoreRows_spec part1460 i (by omega) (by omega)
      · by_cases h1468 : i < 1468
        · exact scoreRows_spec part1464 i (by omega) (by omega)
        · exact scoreRows_spec part1468 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
