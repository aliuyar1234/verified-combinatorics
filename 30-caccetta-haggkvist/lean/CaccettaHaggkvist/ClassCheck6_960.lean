import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part960 : scoreRows 960 4 = true := by decide +kernel
private theorem part964 : scoreRows 964 4 = true := by decide +kernel
private theorem part968 : scoreRows 968 4 = true := by decide +kernel
private theorem part972 : scoreRows 972 4 = true := by decide +kernel
private theorem part976 : scoreRows 976 4 = true := by decide +kernel
private theorem part980 : scoreRows 980 4 = true := by decide +kernel
private theorem part984 : scoreRows 984 4 = true := by decide +kernel
private theorem part988 : scoreRows 988 4 = true := by decide +kernel
private theorem part992 : scoreRows 992 4 = true := by decide +kernel
private theorem part996 : scoreRows 996 4 = true := by decide +kernel
private theorem part1000 : scoreRows 1000 4 = true := by decide +kernel
private theorem part1004 : scoreRows 1004 4 = true := by decide +kernel
private theorem part1008 : scoreRows 1008 4 = true := by decide +kernel
private theorem part1012 : scoreRows 1012 4 = true := by decide +kernel
private theorem part1016 : scoreRows 1016 4 = true := by decide +kernel
private theorem part1020 : scoreRows 1020 4 = true := by decide +kernel
theorem negativeFrom960 (i : Nat) (lo : 960 ≤ i) (hi : i < 1024) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h992 : i < 992
  · by_cases h976 : i < 976
    · by_cases h968 : i < 968
      · by_cases h964 : i < 964
        · exact scoreRows_spec part960 i (by omega) (by omega)
        · exact scoreRows_spec part964 i (by omega) (by omega)
      · by_cases h972 : i < 972
        · exact scoreRows_spec part968 i (by omega) (by omega)
        · exact scoreRows_spec part972 i (by omega) (by omega)
    · by_cases h984 : i < 984
      · by_cases h980 : i < 980
        · exact scoreRows_spec part976 i (by omega) (by omega)
        · exact scoreRows_spec part980 i (by omega) (by omega)
      · by_cases h988 : i < 988
        · exact scoreRows_spec part984 i (by omega) (by omega)
        · exact scoreRows_spec part988 i (by omega) (by omega)
  · by_cases h1008 : i < 1008
    · by_cases h1000 : i < 1000
      · by_cases h996 : i < 996
        · exact scoreRows_spec part992 i (by omega) (by omega)
        · exact scoreRows_spec part996 i (by omega) (by omega)
      · by_cases h1004 : i < 1004
        · exact scoreRows_spec part1000 i (by omega) (by omega)
        · exact scoreRows_spec part1004 i (by omega) (by omega)
    · by_cases h1016 : i < 1016
      · by_cases h1012 : i < 1012
        · exact scoreRows_spec part1008 i (by omega) (by omega)
        · exact scoreRows_spec part1012 i (by omega) (by omega)
      · by_cases h1020 : i < 1020
        · exact scoreRows_spec part1016 i (by omega) (by omega)
        · exact scoreRows_spec part1020 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
