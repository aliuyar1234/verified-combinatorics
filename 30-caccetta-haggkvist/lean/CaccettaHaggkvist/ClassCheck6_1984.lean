import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part1984 : scoreRows 1984 4 = true := by decide +kernel
private theorem part1988 : scoreRows 1988 4 = true := by decide +kernel
private theorem part1992 : scoreRows 1992 4 = true := by decide +kernel
private theorem part1996 : scoreRows 1996 4 = true := by decide +kernel
private theorem part2000 : scoreRows 2000 4 = true := by decide +kernel
private theorem part2004 : scoreRows 2004 4 = true := by decide +kernel
private theorem part2008 : scoreRows 2008 4 = true := by decide +kernel
private theorem part2012 : scoreRows 2012 4 = true := by decide +kernel
private theorem part2016 : scoreRows 2016 4 = true := by decide +kernel
private theorem part2020 : scoreRows 2020 4 = true := by decide +kernel
private theorem part2024 : scoreRows 2024 4 = true := by decide +kernel
private theorem part2028 : scoreRows 2028 4 = true := by decide +kernel
private theorem part2032 : scoreRows 2032 4 = true := by decide +kernel
private theorem part2036 : scoreRows 2036 4 = true := by decide +kernel
private theorem part2040 : scoreRows 2040 4 = true := by decide +kernel
private theorem part2044 : scoreRows 2044 4 = true := by decide +kernel
theorem negativeFrom1984 (i : Nat) (lo : 1984 ≤ i) (hi : i < 2048) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h2016 : i < 2016
  · by_cases h2000 : i < 2000
    · by_cases h1992 : i < 1992
      · by_cases h1988 : i < 1988
        · exact scoreRows_spec part1984 i (by omega) (by omega)
        · exact scoreRows_spec part1988 i (by omega) (by omega)
      · by_cases h1996 : i < 1996
        · exact scoreRows_spec part1992 i (by omega) (by omega)
        · exact scoreRows_spec part1996 i (by omega) (by omega)
    · by_cases h2008 : i < 2008
      · by_cases h2004 : i < 2004
        · exact scoreRows_spec part2000 i (by omega) (by omega)
        · exact scoreRows_spec part2004 i (by omega) (by omega)
      · by_cases h2012 : i < 2012
        · exact scoreRows_spec part2008 i (by omega) (by omega)
        · exact scoreRows_spec part2012 i (by omega) (by omega)
  · by_cases h2032 : i < 2032
    · by_cases h2024 : i < 2024
      · by_cases h2020 : i < 2020
        · exact scoreRows_spec part2016 i (by omega) (by omega)
        · exact scoreRows_spec part2020 i (by omega) (by omega)
      · by_cases h2028 : i < 2028
        · exact scoreRows_spec part2024 i (by omega) (by omega)
        · exact scoreRows_spec part2028 i (by omega) (by omega)
    · by_cases h2040 : i < 2040
      · by_cases h2036 : i < 2036
        · exact scoreRows_spec part2032 i (by omega) (by omega)
        · exact scoreRows_spec part2036 i (by omega) (by omega)
      · by_cases h2044 : i < 2044
        · exact scoreRows_spec part2040 i (by omega) (by omega)
        · exact scoreRows_spec part2044 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
