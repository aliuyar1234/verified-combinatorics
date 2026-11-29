import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part64 : scoreRows 64 4 = true := by decide +kernel
private theorem part68 : scoreRows 68 4 = true := by decide +kernel
private theorem part72 : scoreRows 72 4 = true := by decide +kernel
private theorem part76 : scoreRows 76 4 = true := by decide +kernel
private theorem part80 : scoreRows 80 4 = true := by decide +kernel
private theorem part84 : scoreRows 84 4 = true := by decide +kernel
private theorem part88 : scoreRows 88 4 = true := by decide +kernel
private theorem part92 : scoreRows 92 4 = true := by decide +kernel
private theorem part96 : scoreRows 96 4 = true := by decide +kernel
private theorem part100 : scoreRows 100 4 = true := by decide +kernel
private theorem part104 : scoreRows 104 4 = true := by decide +kernel
private theorem part108 : scoreRows 108 4 = true := by decide +kernel
private theorem part112 : scoreRows 112 4 = true := by decide +kernel
private theorem part116 : scoreRows 116 4 = true := by decide +kernel
private theorem part120 : scoreRows 120 4 = true := by decide +kernel
private theorem part124 : scoreRows 124 4 = true := by decide +kernel
theorem negativeFrom64 (i : Nat) (lo : 64 ≤ i) (hi : i < 128) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h96 : i < 96
  · by_cases h80 : i < 80
    · by_cases h72 : i < 72
      · by_cases h68 : i < 68
        · exact scoreRows_spec part64 i (by omega) (by omega)
        · exact scoreRows_spec part68 i (by omega) (by omega)
      · by_cases h76 : i < 76
        · exact scoreRows_spec part72 i (by omega) (by omega)
        · exact scoreRows_spec part76 i (by omega) (by omega)
    · by_cases h88 : i < 88
      · by_cases h84 : i < 84
        · exact scoreRows_spec part80 i (by omega) (by omega)
        · exact scoreRows_spec part84 i (by omega) (by omega)
      · by_cases h92 : i < 92
        · exact scoreRows_spec part88 i (by omega) (by omega)
        · exact scoreRows_spec part92 i (by omega) (by omega)
  · by_cases h112 : i < 112
    · by_cases h104 : i < 104
      · by_cases h100 : i < 100
        · exact scoreRows_spec part96 i (by omega) (by omega)
        · exact scoreRows_spec part100 i (by omega) (by omega)
      · by_cases h108 : i < 108
        · exact scoreRows_spec part104 i (by omega) (by omega)
        · exact scoreRows_spec part108 i (by omega) (by omega)
    · by_cases h120 : i < 120
      · by_cases h116 : i < 116
        · exact scoreRows_spec part112 i (by omega) (by omega)
        · exact scoreRows_spec part116 i (by omega) (by omega)
      · by_cases h124 : i < 124
        · exact scoreRows_spec part120 i (by omega) (by omega)
        · exact scoreRows_spec part124 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
