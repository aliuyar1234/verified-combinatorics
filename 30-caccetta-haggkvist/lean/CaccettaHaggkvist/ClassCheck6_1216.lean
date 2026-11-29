import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part1216 : scoreRows 1216 4 = true := by decide +kernel
private theorem part1220 : scoreRows 1220 4 = true := by decide +kernel
private theorem part1224 : scoreRows 1224 4 = true := by decide +kernel
private theorem part1228 : scoreRows 1228 4 = true := by decide +kernel
private theorem part1232 : scoreRows 1232 4 = true := by decide +kernel
private theorem part1236 : scoreRows 1236 4 = true := by decide +kernel
private theorem part1240 : scoreRows 1240 4 = true := by decide +kernel
private theorem part1244 : scoreRows 1244 4 = true := by decide +kernel
private theorem part1248 : scoreRows 1248 4 = true := by decide +kernel
private theorem part1252 : scoreRows 1252 4 = true := by decide +kernel
private theorem part1256 : scoreRows 1256 4 = true := by decide +kernel
private theorem part1260 : scoreRows 1260 4 = true := by decide +kernel
private theorem part1264 : scoreRows 1264 4 = true := by decide +kernel
private theorem part1268 : scoreRows 1268 4 = true := by decide +kernel
private theorem part1272 : scoreRows 1272 4 = true := by decide +kernel
private theorem part1276 : scoreRows 1276 4 = true := by decide +kernel
theorem negativeFrom1216 (i : Nat) (lo : 1216 ≤ i) (hi : i < 1280) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h1248 : i < 1248
  · by_cases h1232 : i < 1232
    · by_cases h1224 : i < 1224
      · by_cases h1220 : i < 1220
        · exact scoreRows_spec part1216 i (by omega) (by omega)
        · exact scoreRows_spec part1220 i (by omega) (by omega)
      · by_cases h1228 : i < 1228
        · exact scoreRows_spec part1224 i (by omega) (by omega)
        · exact scoreRows_spec part1228 i (by omega) (by omega)
    · by_cases h1240 : i < 1240
      · by_cases h1236 : i < 1236
        · exact scoreRows_spec part1232 i (by omega) (by omega)
        · exact scoreRows_spec part1236 i (by omega) (by omega)
      · by_cases h1244 : i < 1244
        · exact scoreRows_spec part1240 i (by omega) (by omega)
        · exact scoreRows_spec part1244 i (by omega) (by omega)
  · by_cases h1264 : i < 1264
    · by_cases h1256 : i < 1256
      · by_cases h1252 : i < 1252
        · exact scoreRows_spec part1248 i (by omega) (by omega)
        · exact scoreRows_spec part1252 i (by omega) (by omega)
      · by_cases h1260 : i < 1260
        · exact scoreRows_spec part1256 i (by omega) (by omega)
        · exact scoreRows_spec part1260 i (by omega) (by omega)
    · by_cases h1272 : i < 1272
      · by_cases h1268 : i < 1268
        · exact scoreRows_spec part1264 i (by omega) (by omega)
        · exact scoreRows_spec part1268 i (by omega) (by omega)
      · by_cases h1276 : i < 1276
        · exact scoreRows_spec part1272 i (by omega) (by omega)
        · exact scoreRows_spec part1276 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
