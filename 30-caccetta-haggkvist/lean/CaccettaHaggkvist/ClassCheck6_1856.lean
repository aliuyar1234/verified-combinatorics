import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part1856 : scoreRows 1856 4 = true := by decide +kernel
private theorem part1860 : scoreRows 1860 4 = true := by decide +kernel
private theorem part1864 : scoreRows 1864 4 = true := by decide +kernel
private theorem part1868 : scoreRows 1868 4 = true := by decide +kernel
private theorem part1872 : scoreRows 1872 4 = true := by decide +kernel
private theorem part1876 : scoreRows 1876 4 = true := by decide +kernel
private theorem part1880 : scoreRows 1880 4 = true := by decide +kernel
private theorem part1884 : scoreRows 1884 4 = true := by decide +kernel
private theorem part1888 : scoreRows 1888 4 = true := by decide +kernel
private theorem part1892 : scoreRows 1892 4 = true := by decide +kernel
private theorem part1896 : scoreRows 1896 4 = true := by decide +kernel
private theorem part1900 : scoreRows 1900 4 = true := by decide +kernel
private theorem part1904 : scoreRows 1904 4 = true := by decide +kernel
private theorem part1908 : scoreRows 1908 4 = true := by decide +kernel
private theorem part1912 : scoreRows 1912 4 = true := by decide +kernel
private theorem part1916 : scoreRows 1916 4 = true := by decide +kernel
theorem negativeFrom1856 (i : Nat) (lo : 1856 ≤ i) (hi : i < 1920) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h1888 : i < 1888
  · by_cases h1872 : i < 1872
    · by_cases h1864 : i < 1864
      · by_cases h1860 : i < 1860
        · exact scoreRows_spec part1856 i (by omega) (by omega)
        · exact scoreRows_spec part1860 i (by omega) (by omega)
      · by_cases h1868 : i < 1868
        · exact scoreRows_spec part1864 i (by omega) (by omega)
        · exact scoreRows_spec part1868 i (by omega) (by omega)
    · by_cases h1880 : i < 1880
      · by_cases h1876 : i < 1876
        · exact scoreRows_spec part1872 i (by omega) (by omega)
        · exact scoreRows_spec part1876 i (by omega) (by omega)
      · by_cases h1884 : i < 1884
        · exact scoreRows_spec part1880 i (by omega) (by omega)
        · exact scoreRows_spec part1884 i (by omega) (by omega)
  · by_cases h1904 : i < 1904
    · by_cases h1896 : i < 1896
      · by_cases h1892 : i < 1892
        · exact scoreRows_spec part1888 i (by omega) (by omega)
        · exact scoreRows_spec part1892 i (by omega) (by omega)
      · by_cases h1900 : i < 1900
        · exact scoreRows_spec part1896 i (by omega) (by omega)
        · exact scoreRows_spec part1900 i (by omega) (by omega)
    · by_cases h1912 : i < 1912
      · by_cases h1908 : i < 1908
        · exact scoreRows_spec part1904 i (by omega) (by omega)
        · exact scoreRows_spec part1908 i (by omega) (by omega)
      · by_cases h1916 : i < 1916
        · exact scoreRows_spec part1912 i (by omega) (by omega)
        · exact scoreRows_spec part1916 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
