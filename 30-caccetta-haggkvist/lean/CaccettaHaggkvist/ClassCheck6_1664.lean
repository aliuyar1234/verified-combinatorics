import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part1664 : scoreRows 1664 4 = true := by decide +kernel
private theorem part1668 : scoreRows 1668 4 = true := by decide +kernel
private theorem part1672 : scoreRows 1672 4 = true := by decide +kernel
private theorem part1676 : scoreRows 1676 4 = true := by decide +kernel
private theorem part1680 : scoreRows 1680 4 = true := by decide +kernel
private theorem part1684 : scoreRows 1684 4 = true := by decide +kernel
private theorem part1688 : scoreRows 1688 4 = true := by decide +kernel
private theorem part1692 : scoreRows 1692 4 = true := by decide +kernel
private theorem part1696 : scoreRows 1696 4 = true := by decide +kernel
private theorem part1700 : scoreRows 1700 4 = true := by decide +kernel
private theorem part1704 : scoreRows 1704 4 = true := by decide +kernel
private theorem part1708 : scoreRows 1708 4 = true := by decide +kernel
private theorem part1712 : scoreRows 1712 4 = true := by decide +kernel
private theorem part1716 : scoreRows 1716 4 = true := by decide +kernel
private theorem part1720 : scoreRows 1720 4 = true := by decide +kernel
private theorem part1724 : scoreRows 1724 4 = true := by decide +kernel
theorem negativeFrom1664 (i : Nat) (lo : 1664 ≤ i) (hi : i < 1728) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h1696 : i < 1696
  · by_cases h1680 : i < 1680
    · by_cases h1672 : i < 1672
      · by_cases h1668 : i < 1668
        · exact scoreRows_spec part1664 i (by omega) (by omega)
        · exact scoreRows_spec part1668 i (by omega) (by omega)
      · by_cases h1676 : i < 1676
        · exact scoreRows_spec part1672 i (by omega) (by omega)
        · exact scoreRows_spec part1676 i (by omega) (by omega)
    · by_cases h1688 : i < 1688
      · by_cases h1684 : i < 1684
        · exact scoreRows_spec part1680 i (by omega) (by omega)
        · exact scoreRows_spec part1684 i (by omega) (by omega)
      · by_cases h1692 : i < 1692
        · exact scoreRows_spec part1688 i (by omega) (by omega)
        · exact scoreRows_spec part1692 i (by omega) (by omega)
  · by_cases h1712 : i < 1712
    · by_cases h1704 : i < 1704
      · by_cases h1700 : i < 1700
        · exact scoreRows_spec part1696 i (by omega) (by omega)
        · exact scoreRows_spec part1700 i (by omega) (by omega)
      · by_cases h1708 : i < 1708
        · exact scoreRows_spec part1704 i (by omega) (by omega)
        · exact scoreRows_spec part1708 i (by omega) (by omega)
    · by_cases h1720 : i < 1720
      · by_cases h1716 : i < 1716
        · exact scoreRows_spec part1712 i (by omega) (by omega)
        · exact scoreRows_spec part1716 i (by omega) (by omega)
      · by_cases h1724 : i < 1724
        · exact scoreRows_spec part1720 i (by omega) (by omega)
        · exact scoreRows_spec part1724 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
