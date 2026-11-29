import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part256 : scoreRows 256 4 = true := by decide +kernel
private theorem part260 : scoreRows 260 4 = true := by decide +kernel
private theorem part264 : scoreRows 264 4 = true := by decide +kernel
private theorem part268 : scoreRows 268 4 = true := by decide +kernel
private theorem part272 : scoreRows 272 4 = true := by decide +kernel
private theorem part276 : scoreRows 276 4 = true := by decide +kernel
private theorem part280 : scoreRows 280 4 = true := by decide +kernel
private theorem part284 : scoreRows 284 4 = true := by decide +kernel
private theorem part288 : scoreRows 288 4 = true := by decide +kernel
private theorem part292 : scoreRows 292 4 = true := by decide +kernel
private theorem part296 : scoreRows 296 4 = true := by decide +kernel
private theorem part300 : scoreRows 300 4 = true := by decide +kernel
private theorem part304 : scoreRows 304 4 = true := by decide +kernel
private theorem part308 : scoreRows 308 4 = true := by decide +kernel
private theorem part312 : scoreRows 312 4 = true := by decide +kernel
private theorem part316 : scoreRows 316 4 = true := by decide +kernel
theorem negativeFrom256 (i : Nat) (lo : 256 ≤ i) (hi : i < 320) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h288 : i < 288
  · by_cases h272 : i < 272
    · by_cases h264 : i < 264
      · by_cases h260 : i < 260
        · exact scoreRows_spec part256 i (by omega) (by omega)
        · exact scoreRows_spec part260 i (by omega) (by omega)
      · by_cases h268 : i < 268
        · exact scoreRows_spec part264 i (by omega) (by omega)
        · exact scoreRows_spec part268 i (by omega) (by omega)
    · by_cases h280 : i < 280
      · by_cases h276 : i < 276
        · exact scoreRows_spec part272 i (by omega) (by omega)
        · exact scoreRows_spec part276 i (by omega) (by omega)
      · by_cases h284 : i < 284
        · exact scoreRows_spec part280 i (by omega) (by omega)
        · exact scoreRows_spec part284 i (by omega) (by omega)
  · by_cases h304 : i < 304
    · by_cases h296 : i < 296
      · by_cases h292 : i < 292
        · exact scoreRows_spec part288 i (by omega) (by omega)
        · exact scoreRows_spec part292 i (by omega) (by omega)
      · by_cases h300 : i < 300
        · exact scoreRows_spec part296 i (by omega) (by omega)
        · exact scoreRows_spec part300 i (by omega) (by omega)
    · by_cases h312 : i < 312
      · by_cases h308 : i < 308
        · exact scoreRows_spec part304 i (by omega) (by omega)
        · exact scoreRows_spec part308 i (by omega) (by omega)
      · by_cases h316 : i < 316
        · exact scoreRows_spec part312 i (by omega) (by omega)
        · exact scoreRows_spec part316 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
