import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part3008 : scoreRows 3008 4 = true := by decide +kernel
private theorem part3012 : scoreRows 3012 4 = true := by decide +kernel
private theorem part3016 : scoreRows 3016 4 = true := by decide +kernel
private theorem part3020 : scoreRows 3020 4 = true := by decide +kernel
private theorem part3024 : scoreRows 3024 4 = true := by decide +kernel
private theorem part3028 : scoreRows 3028 4 = true := by decide +kernel
private theorem part3032 : scoreRows 3032 4 = true := by decide +kernel
private theorem part3036 : scoreRows 3036 4 = true := by decide +kernel
private theorem part3040 : scoreRows 3040 4 = true := by decide +kernel
private theorem part3044 : scoreRows 3044 4 = true := by decide +kernel
private theorem part3048 : scoreRows 3048 4 = true := by decide +kernel
private theorem part3052 : scoreRows 3052 4 = true := by decide +kernel
private theorem part3056 : scoreRows 3056 4 = true := by decide +kernel
private theorem part3060 : scoreRows 3060 4 = true := by decide +kernel
private theorem part3064 : scoreRows 3064 4 = true := by decide +kernel
private theorem part3068 : scoreRows 3068 4 = true := by decide +kernel
theorem negativeFrom3008 (i : Nat) (lo : 3008 ≤ i) (hi : i < 3072) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h3040 : i < 3040
  · by_cases h3024 : i < 3024
    · by_cases h3016 : i < 3016
      · by_cases h3012 : i < 3012
        · exact scoreRows_spec part3008 i (by omega) (by omega)
        · exact scoreRows_spec part3012 i (by omega) (by omega)
      · by_cases h3020 : i < 3020
        · exact scoreRows_spec part3016 i (by omega) (by omega)
        · exact scoreRows_spec part3020 i (by omega) (by omega)
    · by_cases h3032 : i < 3032
      · by_cases h3028 : i < 3028
        · exact scoreRows_spec part3024 i (by omega) (by omega)
        · exact scoreRows_spec part3028 i (by omega) (by omega)
      · by_cases h3036 : i < 3036
        · exact scoreRows_spec part3032 i (by omega) (by omega)
        · exact scoreRows_spec part3036 i (by omega) (by omega)
  · by_cases h3056 : i < 3056
    · by_cases h3048 : i < 3048
      · by_cases h3044 : i < 3044
        · exact scoreRows_spec part3040 i (by omega) (by omega)
        · exact scoreRows_spec part3044 i (by omega) (by omega)
      · by_cases h3052 : i < 3052
        · exact scoreRows_spec part3048 i (by omega) (by omega)
        · exact scoreRows_spec part3052 i (by omega) (by omega)
    · by_cases h3064 : i < 3064
      · by_cases h3060 : i < 3060
        · exact scoreRows_spec part3056 i (by omega) (by omega)
        · exact scoreRows_spec part3060 i (by omega) (by omega)
      · by_cases h3068 : i < 3068
        · exact scoreRows_spec part3064 i (by omega) (by omega)
        · exact scoreRows_spec part3068 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
