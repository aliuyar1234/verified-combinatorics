import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part1728 : scoreRows 1728 4 = true := by decide +kernel
private theorem part1732 : scoreRows 1732 4 = true := by decide +kernel
private theorem part1736 : scoreRows 1736 4 = true := by decide +kernel
private theorem part1740 : scoreRows 1740 4 = true := by decide +kernel
private theorem part1744 : scoreRows 1744 4 = true := by decide +kernel
private theorem part1748 : scoreRows 1748 4 = true := by decide +kernel
private theorem part1752 : scoreRows 1752 4 = true := by decide +kernel
private theorem part1756 : scoreRows 1756 4 = true := by decide +kernel
private theorem part1760 : scoreRows 1760 4 = true := by decide +kernel
private theorem part1764 : scoreRows 1764 4 = true := by decide +kernel
private theorem part1768 : scoreRows 1768 4 = true := by decide +kernel
private theorem part1772 : scoreRows 1772 4 = true := by decide +kernel
private theorem part1776 : scoreRows 1776 4 = true := by decide +kernel
private theorem part1780 : scoreRows 1780 4 = true := by decide +kernel
private theorem part1784 : scoreRows 1784 4 = true := by decide +kernel
private theorem part1788 : scoreRows 1788 4 = true := by decide +kernel
theorem negativeFrom1728 (i : Nat) (lo : 1728 ≤ i) (hi : i < 1792) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h1760 : i < 1760
  · by_cases h1744 : i < 1744
    · by_cases h1736 : i < 1736
      · by_cases h1732 : i < 1732
        · exact scoreRows_spec part1728 i (by omega) (by omega)
        · exact scoreRows_spec part1732 i (by omega) (by omega)
      · by_cases h1740 : i < 1740
        · exact scoreRows_spec part1736 i (by omega) (by omega)
        · exact scoreRows_spec part1740 i (by omega) (by omega)
    · by_cases h1752 : i < 1752
      · by_cases h1748 : i < 1748
        · exact scoreRows_spec part1744 i (by omega) (by omega)
        · exact scoreRows_spec part1748 i (by omega) (by omega)
      · by_cases h1756 : i < 1756
        · exact scoreRows_spec part1752 i (by omega) (by omega)
        · exact scoreRows_spec part1756 i (by omega) (by omega)
  · by_cases h1776 : i < 1776
    · by_cases h1768 : i < 1768
      · by_cases h1764 : i < 1764
        · exact scoreRows_spec part1760 i (by omega) (by omega)
        · exact scoreRows_spec part1764 i (by omega) (by omega)
      · by_cases h1772 : i < 1772
        · exact scoreRows_spec part1768 i (by omega) (by omega)
        · exact scoreRows_spec part1772 i (by omega) (by omega)
    · by_cases h1784 : i < 1784
      · by_cases h1780 : i < 1780
        · exact scoreRows_spec part1776 i (by omega) (by omega)
        · exact scoreRows_spec part1780 i (by omega) (by omega)
      · by_cases h1788 : i < 1788
        · exact scoreRows_spec part1784 i (by omega) (by omega)
        · exact scoreRows_spec part1788 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
