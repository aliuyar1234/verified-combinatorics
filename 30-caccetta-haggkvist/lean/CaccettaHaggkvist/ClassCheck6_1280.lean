import CaccettaHaggkvist.ClassCheckDefs6

namespace CaccettaHaggkvist.Canon6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem part1280 : scoreRows 1280 4 = true := by decide +kernel
private theorem part1284 : scoreRows 1284 4 = true := by decide +kernel
private theorem part1288 : scoreRows 1288 4 = true := by decide +kernel
private theorem part1292 : scoreRows 1292 4 = true := by decide +kernel
private theorem part1296 : scoreRows 1296 4 = true := by decide +kernel
private theorem part1300 : scoreRows 1300 4 = true := by decide +kernel
private theorem part1304 : scoreRows 1304 4 = true := by decide +kernel
private theorem part1308 : scoreRows 1308 4 = true := by decide +kernel
private theorem part1312 : scoreRows 1312 4 = true := by decide +kernel
private theorem part1316 : scoreRows 1316 4 = true := by decide +kernel
private theorem part1320 : scoreRows 1320 4 = true := by decide +kernel
private theorem part1324 : scoreRows 1324 4 = true := by decide +kernel
private theorem part1328 : scoreRows 1328 4 = true := by decide +kernel
private theorem part1332 : scoreRows 1332 4 = true := by decide +kernel
private theorem part1336 : scoreRows 1336 4 = true := by decide +kernel
private theorem part1340 : scoreRows 1340 4 = true := by decide +kernel
theorem negativeFrom1280 (i : Nat) (lo : 1280 ≤ i) (hi : i < 1344) : recordGate (tables.rep 6 i) < 0 := by
  by_cases h1312 : i < 1312
  · by_cases h1296 : i < 1296
    · by_cases h1288 : i < 1288
      · by_cases h1284 : i < 1284
        · exact scoreRows_spec part1280 i (by omega) (by omega)
        · exact scoreRows_spec part1284 i (by omega) (by omega)
      · by_cases h1292 : i < 1292
        · exact scoreRows_spec part1288 i (by omega) (by omega)
        · exact scoreRows_spec part1292 i (by omega) (by omega)
    · by_cases h1304 : i < 1304
      · by_cases h1300 : i < 1300
        · exact scoreRows_spec part1296 i (by omega) (by omega)
        · exact scoreRows_spec part1300 i (by omega) (by omega)
      · by_cases h1308 : i < 1308
        · exact scoreRows_spec part1304 i (by omega) (by omega)
        · exact scoreRows_spec part1308 i (by omega) (by omega)
  · by_cases h1328 : i < 1328
    · by_cases h1320 : i < 1320
      · by_cases h1316 : i < 1316
        · exact scoreRows_spec part1312 i (by omega) (by omega)
        · exact scoreRows_spec part1316 i (by omega) (by omega)
      · by_cases h1324 : i < 1324
        · exact scoreRows_spec part1320 i (by omega) (by omega)
        · exact scoreRows_spec part1324 i (by omega) (by omega)
    · by_cases h1336 : i < 1336
      · by_cases h1332 : i < 1332
        · exact scoreRows_spec part1328 i (by omega) (by omega)
        · exact scoreRows_spec part1332 i (by omega) (by omega)
      · by_cases h1340 : i < 1340
        · exact scoreRows_spec part1336 i (by omega) (by omega)
        · exact scoreRows_spec part1340 i (by omega) (by omega)

end CaccettaHaggkvist.Canon6
