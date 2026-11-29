import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part4224 : scoreRows 4224 4 = true := by decide +kernel
private theorem part4228 : scoreRows 4228 4 = true := by decide +kernel
private theorem part4232 : scoreRows 4232 4 = true := by decide +kernel
private theorem part4236 : scoreRows 4236 4 = true := by decide +kernel
private theorem part4240 : scoreRows 4240 4 = true := by decide +kernel
private theorem part4244 : scoreRows 4244 4 = true := by decide +kernel
private theorem part4248 : scoreRows 4248 4 = true := by decide +kernel
private theorem part4252 : scoreRows 4252 4 = true := by decide +kernel
private theorem part4256 : scoreRows 4256 4 = true := by decide +kernel
private theorem part4260 : scoreRows 4260 4 = true := by decide +kernel
private theorem part4264 : scoreRows 4264 4 = true := by decide +kernel
private theorem part4268 : scoreRows 4268 4 = true := by decide +kernel
private theorem part4272 : scoreRows 4272 4 = true := by decide +kernel
private theorem part4276 : scoreRows 4276 4 = true := by decide +kernel
private theorem part4280 : scoreRows 4280 4 = true := by decide +kernel
private theorem part4284 : scoreRows 4284 4 = true := by decide +kernel
theorem negativeFrom4224 (i : Nat) (lo : 4224 ≤ i) (hi : i < 4288) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h4256 : i < 4256
  · by_cases h4240 : i < 4240
    · by_cases h4232 : i < 4232
      · by_cases h4228 : i < 4228
        · exact scoreRows_spec part4224 i (by omega) (by omega)
        · exact scoreRows_spec part4228 i (by omega) (by omega)
      · by_cases h4236 : i < 4236
        · exact scoreRows_spec part4232 i (by omega) (by omega)
        · exact scoreRows_spec part4236 i (by omega) (by omega)
    · by_cases h4248 : i < 4248
      · by_cases h4244 : i < 4244
        · exact scoreRows_spec part4240 i (by omega) (by omega)
        · exact scoreRows_spec part4244 i (by omega) (by omega)
      · by_cases h4252 : i < 4252
        · exact scoreRows_spec part4248 i (by omega) (by omega)
        · exact scoreRows_spec part4252 i (by omega) (by omega)
  · by_cases h4272 : i < 4272
    · by_cases h4264 : i < 4264
      · by_cases h4260 : i < 4260
        · exact scoreRows_spec part4256 i (by omega) (by omega)
        · exact scoreRows_spec part4260 i (by omega) (by omega)
      · by_cases h4268 : i < 4268
        · exact scoreRows_spec part4264 i (by omega) (by omega)
        · exact scoreRows_spec part4268 i (by omega) (by omega)
    · by_cases h4280 : i < 4280
      · by_cases h4276 : i < 4276
        · exact scoreRows_spec part4272 i (by omega) (by omega)
        · exact scoreRows_spec part4276 i (by omega) (by omega)
      · by_cases h4284 : i < 4284
        · exact scoreRows_spec part4280 i (by omega) (by omega)
        · exact scoreRows_spec part4284 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
