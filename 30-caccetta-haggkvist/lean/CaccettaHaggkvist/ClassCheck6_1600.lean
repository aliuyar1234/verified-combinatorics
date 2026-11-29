import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part1600 : scoreRows 1600 4 = true := by decide +kernel
private theorem part1604 : scoreRows 1604 4 = true := by decide +kernel
private theorem part1608 : scoreRows 1608 4 = true := by decide +kernel
private theorem part1612 : scoreRows 1612 4 = true := by decide +kernel
private theorem part1616 : scoreRows 1616 4 = true := by decide +kernel
private theorem part1620 : scoreRows 1620 4 = true := by decide +kernel
private theorem part1624 : scoreRows 1624 4 = true := by decide +kernel
private theorem part1628 : scoreRows 1628 4 = true := by decide +kernel
private theorem part1632 : scoreRows 1632 4 = true := by decide +kernel
private theorem part1636 : scoreRows 1636 4 = true := by decide +kernel
private theorem part1640 : scoreRows 1640 4 = true := by decide +kernel
private theorem part1644 : scoreRows 1644 4 = true := by decide +kernel
private theorem part1648 : scoreRows 1648 4 = true := by decide +kernel
private theorem part1652 : scoreRows 1652 4 = true := by decide +kernel
private theorem part1656 : scoreRows 1656 4 = true := by decide +kernel
private theorem part1660 : scoreRows 1660 4 = true := by decide +kernel
theorem negativeFrom1600 (i : Nat) (lo : 1600 ≤ i) (hi : i < 1664) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h1632 : i < 1632
  · by_cases h1616 : i < 1616
    · by_cases h1608 : i < 1608
      · by_cases h1604 : i < 1604
        · exact scoreRows_spec part1600 i (by omega) (by omega)
        · exact scoreRows_spec part1604 i (by omega) (by omega)
      · by_cases h1612 : i < 1612
        · exact scoreRows_spec part1608 i (by omega) (by omega)
        · exact scoreRows_spec part1612 i (by omega) (by omega)
    · by_cases h1624 : i < 1624
      · by_cases h1620 : i < 1620
        · exact scoreRows_spec part1616 i (by omega) (by omega)
        · exact scoreRows_spec part1620 i (by omega) (by omega)
      · by_cases h1628 : i < 1628
        · exact scoreRows_spec part1624 i (by omega) (by omega)
        · exact scoreRows_spec part1628 i (by omega) (by omega)
  · by_cases h1648 : i < 1648
    · by_cases h1640 : i < 1640
      · by_cases h1636 : i < 1636
        · exact scoreRows_spec part1632 i (by omega) (by omega)
        · exact scoreRows_spec part1636 i (by omega) (by omega)
      · by_cases h1644 : i < 1644
        · exact scoreRows_spec part1640 i (by omega) (by omega)
        · exact scoreRows_spec part1644 i (by omega) (by omega)
    · by_cases h1656 : i < 1656
      · by_cases h1652 : i < 1652
        · exact scoreRows_spec part1648 i (by omega) (by omega)
        · exact scoreRows_spec part1652 i (by omega) (by omega)
      · by_cases h1660 : i < 1660
        · exact scoreRows_spec part1656 i (by omega) (by omega)
        · exact scoreRows_spec part1660 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
