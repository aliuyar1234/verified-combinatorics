import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B13
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five1248 : run (FastFive.check .five) 1248 4 = true := by decide +kernel
private theorem five1252 : run (FastFive.check .five) 1252 4 = true := by decide +kernel
private theorem five1256 : run (FastFive.check .five) 1256 4 = true := by decide +kernel
private theorem five1260 : run (FastFive.check .five) 1260 4 = true := by decide +kernel
private theorem five1264 : run (FastFive.check .five) 1264 4 = true := by decide +kernel
private theorem five1268 : run (FastFive.check .five) 1268 4 = true := by decide +kernel
private theorem five1272 : run (FastFive.check .five) 1272 4 = true := by decide +kernel
private theorem five1276 : run (FastFive.check .five) 1276 4 = true := by decide +kernel
private theorem five1280 : run (FastFive.check .five) 1280 4 = true := by decide +kernel
private theorem five1284 : run (FastFive.check .five) 1284 4 = true := by decide +kernel
private theorem five1288 : run (FastFive.check .five) 1288 4 = true := by decide +kernel
private theorem five1292 : run (FastFive.check .five) 1292 4 = true := by decide +kernel
private theorem five1296 : run (FastFive.check .five) 1296 4 = true := by decide +kernel
private theorem five1300 : run (FastFive.check .five) 1300 4 = true := by decide +kernel
private theorem five1304 : run (FastFive.check .five) 1304 4 = true := by decide +kernel
private theorem five1308 : run (FastFive.check .five) 1308 4 = true := by decide +kernel
private theorem five1312 : run (FastFive.check .five) 1312 4 = true := by decide +kernel
private theorem five1316 : run (FastFive.check .five) 1316 4 = true := by decide +kernel
private theorem five1320 : run (FastFive.check .five) 1320 4 = true := by decide +kernel
private theorem five1324 : run (FastFive.check .five) 1324 4 = true := by decide +kernel
private theorem five1328 : run (FastFive.check .five) 1328 4 = true := by decide +kernel
private theorem five1332 : run (FastFive.check .five) 1332 4 = true := by decide +kernel
private theorem five1336 : run (FastFive.check .five) 1336 4 = true := by decide +kernel
private theorem five1340 : run (FastFive.check .five) 1340 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 1248 1344 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five1248) (join (sound five1252) (sound five1256))) (join (sound five1260) (join (sound five1264) (sound five1268)))) (join (join (sound five1272) (join (sound five1276) (sound five1280))) (join (sound five1284) (join (sound five1288) (sound five1292))))) (join (join (join (sound five1296) (join (sound five1300) (sound five1304))) (join (sound five1308) (join (sound five1312) (sound five1316)))) (join (join (sound five1320) (join (sound five1324) (sound five1328))) (join (sound five1332) (join (sound five1336) (sound five1340)))))) : Span (FastFive.check .five) 1248 1344) i lo hi
end TuranK4Minus.ShapeChecks7.B13
