import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part1472 : scoreRows 1472 4 = true := by decide +kernel
private theorem part1476 : scoreRows 1476 4 = true := by decide +kernel
private theorem part1480 : scoreRows 1480 4 = true := by decide +kernel
private theorem part1484 : scoreRows 1484 4 = true := by decide +kernel
private theorem part1488 : scoreRows 1488 4 = true := by decide +kernel
private theorem part1492 : scoreRows 1492 4 = true := by decide +kernel
private theorem part1496 : scoreRows 1496 4 = true := by decide +kernel
private theorem part1500 : scoreRows 1500 4 = true := by decide +kernel
private theorem part1504 : scoreRows 1504 4 = true := by decide +kernel
private theorem part1508 : scoreRows 1508 4 = true := by decide +kernel
private theorem part1512 : scoreRows 1512 4 = true := by decide +kernel
private theorem part1516 : scoreRows 1516 4 = true := by decide +kernel
private theorem part1520 : scoreRows 1520 4 = true := by decide +kernel
private theorem part1524 : scoreRows 1524 4 = true := by decide +kernel
private theorem part1528 : scoreRows 1528 4 = true := by decide +kernel
private theorem part1532 : scoreRows 1532 4 = true := by decide +kernel
theorem negativeFrom1472 (i : Nat) (lo : 1472 ≤ i) (hi : i < 1536) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h1504 : i < 1504
  · by_cases h1488 : i < 1488
    · by_cases h1480 : i < 1480
      · by_cases h1476 : i < 1476
        · exact scoreRows_spec part1472 i (by omega) (by omega)
        · exact scoreRows_spec part1476 i (by omega) (by omega)
      · by_cases h1484 : i < 1484
        · exact scoreRows_spec part1480 i (by omega) (by omega)
        · exact scoreRows_spec part1484 i (by omega) (by omega)
    · by_cases h1496 : i < 1496
      · by_cases h1492 : i < 1492
        · exact scoreRows_spec part1488 i (by omega) (by omega)
        · exact scoreRows_spec part1492 i (by omega) (by omega)
      · by_cases h1500 : i < 1500
        · exact scoreRows_spec part1496 i (by omega) (by omega)
        · exact scoreRows_spec part1500 i (by omega) (by omega)
  · by_cases h1520 : i < 1520
    · by_cases h1512 : i < 1512
      · by_cases h1508 : i < 1508
        · exact scoreRows_spec part1504 i (by omega) (by omega)
        · exact scoreRows_spec part1508 i (by omega) (by omega)
      · by_cases h1516 : i < 1516
        · exact scoreRows_spec part1512 i (by omega) (by omega)
        · exact scoreRows_spec part1516 i (by omega) (by omega)
    · by_cases h1528 : i < 1528
      · by_cases h1524 : i < 1524
        · exact scoreRows_spec part1520 i (by omega) (by omega)
        · exact scoreRows_spec part1524 i (by omega) (by omega)
      · by_cases h1532 : i < 1532
        · exact scoreRows_spec part1528 i (by omega) (by omega)
        · exact scoreRows_spec part1532 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
