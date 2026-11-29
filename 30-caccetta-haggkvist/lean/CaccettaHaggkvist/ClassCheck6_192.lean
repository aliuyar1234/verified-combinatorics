import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part192 : scoreRows 192 4 = true := by decide +kernel
private theorem part196 : scoreRows 196 4 = true := by decide +kernel
private theorem part200 : scoreRows 200 4 = true := by decide +kernel
private theorem part204 : scoreRows 204 4 = true := by decide +kernel
private theorem part208 : scoreRows 208 4 = true := by decide +kernel
private theorem part212 : scoreRows 212 4 = true := by decide +kernel
private theorem part216 : scoreRows 216 4 = true := by decide +kernel
private theorem part220 : scoreRows 220 4 = true := by decide +kernel
private theorem part224 : scoreRows 224 4 = true := by decide +kernel
private theorem part228 : scoreRows 228 4 = true := by decide +kernel
private theorem part232 : scoreRows 232 4 = true := by decide +kernel
private theorem part236 : scoreRows 236 4 = true := by decide +kernel
private theorem part240 : scoreRows 240 4 = true := by decide +kernel
private theorem part244 : scoreRows 244 4 = true := by decide +kernel
private theorem part248 : scoreRows 248 4 = true := by decide +kernel
private theorem part252 : scoreRows 252 4 = true := by decide +kernel
theorem negativeFrom192 (i : Nat) (lo : 192 ≤ i) (hi : i < 256) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h224 : i < 224
  · by_cases h208 : i < 208
    · by_cases h200 : i < 200
      · by_cases h196 : i < 196
        · exact scoreRows_spec part192 i (by omega) (by omega)
        · exact scoreRows_spec part196 i (by omega) (by omega)
      · by_cases h204 : i < 204
        · exact scoreRows_spec part200 i (by omega) (by omega)
        · exact scoreRows_spec part204 i (by omega) (by omega)
    · by_cases h216 : i < 216
      · by_cases h212 : i < 212
        · exact scoreRows_spec part208 i (by omega) (by omega)
        · exact scoreRows_spec part212 i (by omega) (by omega)
      · by_cases h220 : i < 220
        · exact scoreRows_spec part216 i (by omega) (by omega)
        · exact scoreRows_spec part220 i (by omega) (by omega)
  · by_cases h240 : i < 240
    · by_cases h232 : i < 232
      · by_cases h228 : i < 228
        · exact scoreRows_spec part224 i (by omega) (by omega)
        · exact scoreRows_spec part228 i (by omega) (by omega)
      · by_cases h236 : i < 236
        · exact scoreRows_spec part232 i (by omega) (by omega)
        · exact scoreRows_spec part236 i (by omega) (by omega)
    · by_cases h248 : i < 248
      · by_cases h244 : i < 244
        · exact scoreRows_spec part240 i (by omega) (by omega)
        · exact scoreRows_spec part244 i (by omega) (by omega)
      · by_cases h252 : i < 252
        · exact scoreRows_spec part248 i (by omega) (by omega)
        · exact scoreRows_spec part252 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
