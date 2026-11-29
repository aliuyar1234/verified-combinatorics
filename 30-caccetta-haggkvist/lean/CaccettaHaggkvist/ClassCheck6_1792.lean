import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part1792 : scoreRows 1792 4 = true := by decide +kernel
private theorem part1796 : scoreRows 1796 4 = true := by decide +kernel
private theorem part1800 : scoreRows 1800 4 = true := by decide +kernel
private theorem part1804 : scoreRows 1804 4 = true := by decide +kernel
private theorem part1808 : scoreRows 1808 4 = true := by decide +kernel
private theorem part1812 : scoreRows 1812 4 = true := by decide +kernel
private theorem part1816 : scoreRows 1816 4 = true := by decide +kernel
private theorem part1820 : scoreRows 1820 4 = true := by decide +kernel
private theorem part1824 : scoreRows 1824 4 = true := by decide +kernel
private theorem part1828 : scoreRows 1828 4 = true := by decide +kernel
private theorem part1832 : scoreRows 1832 4 = true := by decide +kernel
private theorem part1836 : scoreRows 1836 4 = true := by decide +kernel
private theorem part1840 : scoreRows 1840 4 = true := by decide +kernel
private theorem part1844 : scoreRows 1844 4 = true := by decide +kernel
private theorem part1848 : scoreRows 1848 4 = true := by decide +kernel
private theorem part1852 : scoreRows 1852 4 = true := by decide +kernel
theorem negativeFrom1792 (i : Nat) (lo : 1792 ≤ i) (hi : i < 1856) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h1824 : i < 1824
  · by_cases h1808 : i < 1808
    · by_cases h1800 : i < 1800
      · by_cases h1796 : i < 1796
        · exact scoreRows_spec part1792 i (by omega) (by omega)
        · exact scoreRows_spec part1796 i (by omega) (by omega)
      · by_cases h1804 : i < 1804
        · exact scoreRows_spec part1800 i (by omega) (by omega)
        · exact scoreRows_spec part1804 i (by omega) (by omega)
    · by_cases h1816 : i < 1816
      · by_cases h1812 : i < 1812
        · exact scoreRows_spec part1808 i (by omega) (by omega)
        · exact scoreRows_spec part1812 i (by omega) (by omega)
      · by_cases h1820 : i < 1820
        · exact scoreRows_spec part1816 i (by omega) (by omega)
        · exact scoreRows_spec part1820 i (by omega) (by omega)
  · by_cases h1840 : i < 1840
    · by_cases h1832 : i < 1832
      · by_cases h1828 : i < 1828
        · exact scoreRows_spec part1824 i (by omega) (by omega)
        · exact scoreRows_spec part1828 i (by omega) (by omega)
      · by_cases h1836 : i < 1836
        · exact scoreRows_spec part1832 i (by omega) (by omega)
        · exact scoreRows_spec part1836 i (by omega) (by omega)
    · by_cases h1848 : i < 1848
      · by_cases h1844 : i < 1844
        · exact scoreRows_spec part1840 i (by omega) (by omega)
        · exact scoreRows_spec part1844 i (by omega) (by omega)
      · by_cases h1852 : i < 1852
        · exact scoreRows_spec part1848 i (by omega) (by omega)
        · exact scoreRows_spec part1852 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
