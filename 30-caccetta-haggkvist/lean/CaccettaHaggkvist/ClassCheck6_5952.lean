import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part5952 : scoreRows 5952 4 = true := by decide +kernel
private theorem part5956 : scoreRows 5956 4 = true := by decide +kernel
private theorem part5960 : scoreRows 5960 4 = true := by decide +kernel
private theorem part5964 : scoreRows 5964 4 = true := by decide +kernel
private theorem part5968 : scoreRows 5968 4 = true := by decide +kernel
private theorem part5972 : scoreRows 5972 4 = true := by decide +kernel
private theorem part5976 : scoreRows 5976 4 = true := by decide +kernel
private theorem part5980 : scoreRows 5980 4 = true := by decide +kernel
private theorem part5984 : scoreRows 5984 4 = true := by decide +kernel
private theorem part5988 : scoreRows 5988 4 = true := by decide +kernel
private theorem part5992 : scoreRows 5992 4 = true := by decide +kernel
private theorem part5996 : scoreRows 5996 4 = true := by decide +kernel
private theorem part6000 : scoreRows 6000 4 = true := by decide +kernel
private theorem part6004 : scoreRows 6004 4 = true := by decide +kernel
private theorem part6008 : scoreRows 6008 4 = true := by decide +kernel
private theorem part6012 : scoreRows 6012 4 = true := by decide +kernel
theorem negativeFrom5952 (i : Nat) (lo : 5952 ≤ i) (hi : i < 6016) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h5984 : i < 5984
  · by_cases h5968 : i < 5968
    · by_cases h5960 : i < 5960
      · by_cases h5956 : i < 5956
        · exact scoreRows_spec part5952 i (by omega) (by omega)
        · exact scoreRows_spec part5956 i (by omega) (by omega)
      · by_cases h5964 : i < 5964
        · exact scoreRows_spec part5960 i (by omega) (by omega)
        · exact scoreRows_spec part5964 i (by omega) (by omega)
    · by_cases h5976 : i < 5976
      · by_cases h5972 : i < 5972
        · exact scoreRows_spec part5968 i (by omega) (by omega)
        · exact scoreRows_spec part5972 i (by omega) (by omega)
      · by_cases h5980 : i < 5980
        · exact scoreRows_spec part5976 i (by omega) (by omega)
        · exact scoreRows_spec part5980 i (by omega) (by omega)
  · by_cases h6000 : i < 6000
    · by_cases h5992 : i < 5992
      · by_cases h5988 : i < 5988
        · exact scoreRows_spec part5984 i (by omega) (by omega)
        · exact scoreRows_spec part5988 i (by omega) (by omega)
      · by_cases h5996 : i < 5996
        · exact scoreRows_spec part5992 i (by omega) (by omega)
        · exact scoreRows_spec part5996 i (by omega) (by omega)
    · by_cases h6008 : i < 6008
      · by_cases h6004 : i < 6004
        · exact scoreRows_spec part6000 i (by omega) (by omega)
        · exact scoreRows_spec part6004 i (by omega) (by omega)
      · by_cases h6012 : i < 6012
        · exact scoreRows_spec part6008 i (by omega) (by omega)
        · exact scoreRows_spec part6012 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
