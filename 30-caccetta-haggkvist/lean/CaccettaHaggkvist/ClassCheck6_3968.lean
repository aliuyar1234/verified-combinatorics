import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part3968 : scoreRows 3968 4 = true := by decide +kernel
private theorem part3972 : scoreRows 3972 4 = true := by decide +kernel
private theorem part3976 : scoreRows 3976 4 = true := by decide +kernel
private theorem part3980 : scoreRows 3980 4 = true := by decide +kernel
private theorem part3984 : scoreRows 3984 4 = true := by decide +kernel
private theorem part3988 : scoreRows 3988 4 = true := by decide +kernel
private theorem part3992 : scoreRows 3992 4 = true := by decide +kernel
private theorem part3996 : scoreRows 3996 4 = true := by decide +kernel
private theorem part4000 : scoreRows 4000 4 = true := by decide +kernel
private theorem part4004 : scoreRows 4004 4 = true := by decide +kernel
private theorem part4008 : scoreRows 4008 4 = true := by decide +kernel
private theorem part4012 : scoreRows 4012 4 = true := by decide +kernel
private theorem part4016 : scoreRows 4016 4 = true := by decide +kernel
private theorem part4020 : scoreRows 4020 4 = true := by decide +kernel
private theorem part4024 : scoreRows 4024 4 = true := by decide +kernel
private theorem part4028 : scoreRows 4028 4 = true := by decide +kernel
theorem negativeFrom3968 (i : Nat) (lo : 3968 ≤ i) (hi : i < 4032) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h4000 : i < 4000
  · by_cases h3984 : i < 3984
    · by_cases h3976 : i < 3976
      · by_cases h3972 : i < 3972
        · exact scoreRows_spec part3968 i (by omega) (by omega)
        · exact scoreRows_spec part3972 i (by omega) (by omega)
      · by_cases h3980 : i < 3980
        · exact scoreRows_spec part3976 i (by omega) (by omega)
        · exact scoreRows_spec part3980 i (by omega) (by omega)
    · by_cases h3992 : i < 3992
      · by_cases h3988 : i < 3988
        · exact scoreRows_spec part3984 i (by omega) (by omega)
        · exact scoreRows_spec part3988 i (by omega) (by omega)
      · by_cases h3996 : i < 3996
        · exact scoreRows_spec part3992 i (by omega) (by omega)
        · exact scoreRows_spec part3996 i (by omega) (by omega)
  · by_cases h4016 : i < 4016
    · by_cases h4008 : i < 4008
      · by_cases h4004 : i < 4004
        · exact scoreRows_spec part4000 i (by omega) (by omega)
        · exact scoreRows_spec part4004 i (by omega) (by omega)
      · by_cases h4012 : i < 4012
        · exact scoreRows_spec part4008 i (by omega) (by omega)
        · exact scoreRows_spec part4012 i (by omega) (by omega)
    · by_cases h4024 : i < 4024
      · by_cases h4020 : i < 4020
        · exact scoreRows_spec part4016 i (by omega) (by omega)
        · exact scoreRows_spec part4020 i (by omega) (by omega)
      · by_cases h4028 : i < 4028
        · exact scoreRows_spec part4024 i (by omega) (by omega)
        · exact scoreRows_spec part4028 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
