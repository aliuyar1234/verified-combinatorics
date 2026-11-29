import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part128 : scoreRows 128 4 = true := by decide +kernel
private theorem part132 : scoreRows 132 4 = true := by decide +kernel
private theorem part136 : scoreRows 136 4 = true := by decide +kernel
private theorem part140 : scoreRows 140 4 = true := by decide +kernel
private theorem part144 : scoreRows 144 4 = true := by decide +kernel
private theorem part148 : scoreRows 148 4 = true := by decide +kernel
private theorem part152 : scoreRows 152 4 = true := by decide +kernel
private theorem part156 : scoreRows 156 4 = true := by decide +kernel
private theorem part160 : scoreRows 160 4 = true := by decide +kernel
private theorem part164 : scoreRows 164 4 = true := by decide +kernel
private theorem part168 : scoreRows 168 4 = true := by decide +kernel
private theorem part172 : scoreRows 172 4 = true := by decide +kernel
private theorem part176 : scoreRows 176 4 = true := by decide +kernel
private theorem part180 : scoreRows 180 4 = true := by decide +kernel
private theorem part184 : scoreRows 184 4 = true := by decide +kernel
private theorem part188 : scoreRows 188 4 = true := by decide +kernel
theorem negativeFrom128 (i : Nat) (lo : 128 ≤ i) (hi : i < 192) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h160 : i < 160
  · by_cases h144 : i < 144
    · by_cases h136 : i < 136
      · by_cases h132 : i < 132
        · exact scoreRows_spec part128 i (by omega) (by omega)
        · exact scoreRows_spec part132 i (by omega) (by omega)
      · by_cases h140 : i < 140
        · exact scoreRows_spec part136 i (by omega) (by omega)
        · exact scoreRows_spec part140 i (by omega) (by omega)
    · by_cases h152 : i < 152
      · by_cases h148 : i < 148
        · exact scoreRows_spec part144 i (by omega) (by omega)
        · exact scoreRows_spec part148 i (by omega) (by omega)
      · by_cases h156 : i < 156
        · exact scoreRows_spec part152 i (by omega) (by omega)
        · exact scoreRows_spec part156 i (by omega) (by omega)
  · by_cases h176 : i < 176
    · by_cases h168 : i < 168
      · by_cases h164 : i < 164
        · exact scoreRows_spec part160 i (by omega) (by omega)
        · exact scoreRows_spec part164 i (by omega) (by omega)
      · by_cases h172 : i < 172
        · exact scoreRows_spec part168 i (by omega) (by omega)
        · exact scoreRows_spec part172 i (by omega) (by omega)
    · by_cases h184 : i < 184
      · by_cases h180 : i < 180
        · exact scoreRows_spec part176 i (by omega) (by omega)
        · exact scoreRows_spec part180 i (by omega) (by omega)
      · by_cases h188 : i < 188
        · exact scoreRows_spec part184 i (by omega) (by omega)
        · exact scoreRows_spec part188 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
