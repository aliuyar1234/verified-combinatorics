import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part1536 : scoreRows 1536 4 = true := by decide +kernel
private theorem part1540 : scoreRows 1540 4 = true := by decide +kernel
private theorem part1544 : scoreRows 1544 4 = true := by decide +kernel
private theorem part1548 : scoreRows 1548 4 = true := by decide +kernel
private theorem part1552 : scoreRows 1552 4 = true := by decide +kernel
private theorem part1556 : scoreRows 1556 4 = true := by decide +kernel
private theorem part1560 : scoreRows 1560 4 = true := by decide +kernel
private theorem part1564 : scoreRows 1564 4 = true := by decide +kernel
private theorem part1568 : scoreRows 1568 4 = true := by decide +kernel
private theorem part1572 : scoreRows 1572 4 = true := by decide +kernel
private theorem part1576 : scoreRows 1576 4 = true := by decide +kernel
private theorem part1580 : scoreRows 1580 4 = true := by decide +kernel
private theorem part1584 : scoreRows 1584 4 = true := by decide +kernel
private theorem part1588 : scoreRows 1588 4 = true := by decide +kernel
private theorem part1592 : scoreRows 1592 4 = true := by decide +kernel
private theorem part1596 : scoreRows 1596 4 = true := by decide +kernel
theorem negativeFrom1536 (i : Nat) (lo : 1536 ≤ i) (hi : i < 1600) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h1568 : i < 1568
  · by_cases h1552 : i < 1552
    · by_cases h1544 : i < 1544
      · by_cases h1540 : i < 1540
        · exact scoreRows_spec part1536 i (by omega) (by omega)
        · exact scoreRows_spec part1540 i (by omega) (by omega)
      · by_cases h1548 : i < 1548
        · exact scoreRows_spec part1544 i (by omega) (by omega)
        · exact scoreRows_spec part1548 i (by omega) (by omega)
    · by_cases h1560 : i < 1560
      · by_cases h1556 : i < 1556
        · exact scoreRows_spec part1552 i (by omega) (by omega)
        · exact scoreRows_spec part1556 i (by omega) (by omega)
      · by_cases h1564 : i < 1564
        · exact scoreRows_spec part1560 i (by omega) (by omega)
        · exact scoreRows_spec part1564 i (by omega) (by omega)
  · by_cases h1584 : i < 1584
    · by_cases h1576 : i < 1576
      · by_cases h1572 : i < 1572
        · exact scoreRows_spec part1568 i (by omega) (by omega)
        · exact scoreRows_spec part1572 i (by omega) (by omega)
      · by_cases h1580 : i < 1580
        · exact scoreRows_spec part1576 i (by omega) (by omega)
        · exact scoreRows_spec part1580 i (by omega) (by omega)
    · by_cases h1592 : i < 1592
      · by_cases h1588 : i < 1588
        · exact scoreRows_spec part1584 i (by omega) (by omega)
        · exact scoreRows_spec part1588 i (by omega) (by omega)
      · by_cases h1596 : i < 1596
        · exact scoreRows_spec part1592 i (by omega) (by omega)
        · exact scoreRows_spec part1596 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
