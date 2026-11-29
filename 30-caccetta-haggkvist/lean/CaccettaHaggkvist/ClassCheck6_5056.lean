import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part5056 : scoreRows 5056 4 = true := by decide +kernel
private theorem part5060 : scoreRows 5060 4 = true := by decide +kernel
private theorem part5064 : scoreRows 5064 4 = true := by decide +kernel
private theorem part5068 : scoreRows 5068 4 = true := by decide +kernel
private theorem part5072 : scoreRows 5072 4 = true := by decide +kernel
private theorem part5076 : scoreRows 5076 4 = true := by decide +kernel
private theorem part5080 : scoreRows 5080 4 = true := by decide +kernel
private theorem part5084 : scoreRows 5084 4 = true := by decide +kernel
private theorem part5088 : scoreRows 5088 4 = true := by decide +kernel
private theorem part5092 : scoreRows 5092 4 = true := by decide +kernel
private theorem part5096 : scoreRows 5096 4 = true := by decide +kernel
private theorem part5100 : scoreRows 5100 4 = true := by decide +kernel
private theorem part5104 : scoreRows 5104 4 = true := by decide +kernel
private theorem part5108 : scoreRows 5108 4 = true := by decide +kernel
private theorem part5112 : scoreRows 5112 4 = true := by decide +kernel
private theorem part5116 : scoreRows 5116 4 = true := by decide +kernel
theorem negativeFrom5056 (i : Nat) (lo : 5056 ≤ i) (hi : i < 5120) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h5088 : i < 5088
  · by_cases h5072 : i < 5072
    · by_cases h5064 : i < 5064
      · by_cases h5060 : i < 5060
        · exact scoreRows_spec part5056 i (by omega) (by omega)
        · exact scoreRows_spec part5060 i (by omega) (by omega)
      · by_cases h5068 : i < 5068
        · exact scoreRows_spec part5064 i (by omega) (by omega)
        · exact scoreRows_spec part5068 i (by omega) (by omega)
    · by_cases h5080 : i < 5080
      · by_cases h5076 : i < 5076
        · exact scoreRows_spec part5072 i (by omega) (by omega)
        · exact scoreRows_spec part5076 i (by omega) (by omega)
      · by_cases h5084 : i < 5084
        · exact scoreRows_spec part5080 i (by omega) (by omega)
        · exact scoreRows_spec part5084 i (by omega) (by omega)
  · by_cases h5104 : i < 5104
    · by_cases h5096 : i < 5096
      · by_cases h5092 : i < 5092
        · exact scoreRows_spec part5088 i (by omega) (by omega)
        · exact scoreRows_spec part5092 i (by omega) (by omega)
      · by_cases h5100 : i < 5100
        · exact scoreRows_spec part5096 i (by omega) (by omega)
        · exact scoreRows_spec part5100 i (by omega) (by omega)
    · by_cases h5112 : i < 5112
      · by_cases h5108 : i < 5108
        · exact scoreRows_spec part5104 i (by omega) (by omega)
        · exact scoreRows_spec part5108 i (by omega) (by omega)
      · by_cases h5116 : i < 5116
        · exact scoreRows_spec part5112 i (by omega) (by omega)
        · exact scoreRows_spec part5116 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
