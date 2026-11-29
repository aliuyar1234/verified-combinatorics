import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part4992 : scoreRows 4992 4 = true := by decide +kernel
private theorem part4996 : scoreRows 4996 4 = true := by decide +kernel
private theorem part5000 : scoreRows 5000 4 = true := by decide +kernel
private theorem part5004 : scoreRows 5004 4 = true := by decide +kernel
private theorem part5008 : scoreRows 5008 4 = true := by decide +kernel
private theorem part5012 : scoreRows 5012 4 = true := by decide +kernel
private theorem part5016 : scoreRows 5016 4 = true := by decide +kernel
private theorem part5020 : scoreRows 5020 4 = true := by decide +kernel
private theorem part5024 : scoreRows 5024 4 = true := by decide +kernel
private theorem part5028 : scoreRows 5028 4 = true := by decide +kernel
private theorem part5032 : scoreRows 5032 4 = true := by decide +kernel
private theorem part5036 : scoreRows 5036 4 = true := by decide +kernel
private theorem part5040 : scoreRows 5040 4 = true := by decide +kernel
private theorem part5044 : scoreRows 5044 4 = true := by decide +kernel
private theorem part5048 : scoreRows 5048 4 = true := by decide +kernel
private theorem part5052 : scoreRows 5052 4 = true := by decide +kernel
theorem negativeFrom4992 (i : Nat) (lo : 4992 ≤ i) (hi : i < 5056) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h5024 : i < 5024
  · by_cases h5008 : i < 5008
    · by_cases h5000 : i < 5000
      · by_cases h4996 : i < 4996
        · exact scoreRows_spec part4992 i (by omega) (by omega)
        · exact scoreRows_spec part4996 i (by omega) (by omega)
      · by_cases h5004 : i < 5004
        · exact scoreRows_spec part5000 i (by omega) (by omega)
        · exact scoreRows_spec part5004 i (by omega) (by omega)
    · by_cases h5016 : i < 5016
      · by_cases h5012 : i < 5012
        · exact scoreRows_spec part5008 i (by omega) (by omega)
        · exact scoreRows_spec part5012 i (by omega) (by omega)
      · by_cases h5020 : i < 5020
        · exact scoreRows_spec part5016 i (by omega) (by omega)
        · exact scoreRows_spec part5020 i (by omega) (by omega)
  · by_cases h5040 : i < 5040
    · by_cases h5032 : i < 5032
      · by_cases h5028 : i < 5028
        · exact scoreRows_spec part5024 i (by omega) (by omega)
        · exact scoreRows_spec part5028 i (by omega) (by omega)
      · by_cases h5036 : i < 5036
        · exact scoreRows_spec part5032 i (by omega) (by omega)
        · exact scoreRows_spec part5036 i (by omega) (by omega)
    · by_cases h5048 : i < 5048
      · by_cases h5044 : i < 5044
        · exact scoreRows_spec part5040 i (by omega) (by omega)
        · exact scoreRows_spec part5044 i (by omega) (by omega)
      · by_cases h5052 : i < 5052
        · exact scoreRows_spec part5048 i (by omega) (by omega)
        · exact scoreRows_spec part5052 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
