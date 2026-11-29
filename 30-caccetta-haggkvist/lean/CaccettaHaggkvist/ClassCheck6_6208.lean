import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part6208 : scoreRows 6208 4 = true := by decide +kernel
private theorem part6212 : scoreRows 6212 4 = true := by decide +kernel
private theorem part6216 : scoreRows 6216 4 = true := by decide +kernel
private theorem part6220 : scoreRows 6220 4 = true := by decide +kernel
private theorem part6224 : scoreRows 6224 4 = true := by decide +kernel
private theorem part6228 : scoreRows 6228 4 = true := by decide +kernel
private theorem part6232 : scoreRows 6232 4 = true := by decide +kernel
private theorem part6236 : scoreRows 6236 4 = true := by decide +kernel
private theorem part6240 : scoreRows 6240 4 = true := by decide +kernel
private theorem part6244 : scoreRows 6244 4 = true := by decide +kernel
private theorem part6248 : scoreRows 6248 4 = true := by decide +kernel
private theorem part6252 : scoreRows 6252 4 = true := by decide +kernel
private theorem part6256 : scoreRows 6256 4 = true := by decide +kernel
private theorem part6260 : scoreRows 6260 4 = true := by decide +kernel
private theorem part6264 : scoreRows 6264 4 = true := by decide +kernel
private theorem part6268 : scoreRows 6268 4 = true := by decide +kernel
theorem negativeFrom6208 (i : Nat) (lo : 6208 ≤ i) (hi : i < 6272) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h6240 : i < 6240
  · by_cases h6224 : i < 6224
    · by_cases h6216 : i < 6216
      · by_cases h6212 : i < 6212
        · exact scoreRows_spec part6208 i (by omega) (by omega)
        · exact scoreRows_spec part6212 i (by omega) (by omega)
      · by_cases h6220 : i < 6220
        · exact scoreRows_spec part6216 i (by omega) (by omega)
        · exact scoreRows_spec part6220 i (by omega) (by omega)
    · by_cases h6232 : i < 6232
      · by_cases h6228 : i < 6228
        · exact scoreRows_spec part6224 i (by omega) (by omega)
        · exact scoreRows_spec part6228 i (by omega) (by omega)
      · by_cases h6236 : i < 6236
        · exact scoreRows_spec part6232 i (by omega) (by omega)
        · exact scoreRows_spec part6236 i (by omega) (by omega)
  · by_cases h6256 : i < 6256
    · by_cases h6248 : i < 6248
      · by_cases h6244 : i < 6244
        · exact scoreRows_spec part6240 i (by omega) (by omega)
        · exact scoreRows_spec part6244 i (by omega) (by omega)
      · by_cases h6252 : i < 6252
        · exact scoreRows_spec part6248 i (by omega) (by omega)
        · exact scoreRows_spec part6252 i (by omega) (by omega)
    · by_cases h6264 : i < 6264
      · by_cases h6260 : i < 6260
        · exact scoreRows_spec part6256 i (by omega) (by omega)
        · exact scoreRows_spec part6260 i (by omega) (by omega)
      · by_cases h6268 : i < 6268
        · exact scoreRows_spec part6264 i (by omega) (by omega)
        · exact scoreRows_spec part6268 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
