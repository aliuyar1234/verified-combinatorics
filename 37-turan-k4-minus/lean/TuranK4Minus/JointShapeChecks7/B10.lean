import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B10
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five1280 : run (JointEval.check .five) 1280 4 = true := by decide +kernel
private theorem five1284 : run (JointEval.check .five) 1284 4 = true := by decide +kernel
private theorem five1288 : run (JointEval.check .five) 1288 4 = true := by decide +kernel
private theorem five1292 : run (JointEval.check .five) 1292 4 = true := by decide +kernel
private theorem five1296 : run (JointEval.check .five) 1296 4 = true := by decide +kernel
private theorem five1300 : run (JointEval.check .five) 1300 4 = true := by decide +kernel
private theorem five1304 : run (JointEval.check .five) 1304 4 = true := by decide +kernel
private theorem five1308 : run (JointEval.check .five) 1308 4 = true := by decide +kernel
private theorem five1312 : run (JointEval.check .five) 1312 4 = true := by decide +kernel
private theorem five1316 : run (JointEval.check .five) 1316 4 = true := by decide +kernel
private theorem five1320 : run (JointEval.check .five) 1320 4 = true := by decide +kernel
private theorem five1324 : run (JointEval.check .five) 1324 4 = true := by decide +kernel
private theorem five1328 : run (JointEval.check .five) 1328 4 = true := by decide +kernel
private theorem five1332 : run (JointEval.check .five) 1332 4 = true := by decide +kernel
private theorem five1336 : run (JointEval.check .five) 1336 4 = true := by decide +kernel
private theorem five1340 : run (JointEval.check .five) 1340 4 = true := by decide +kernel
private theorem five1344 : run (JointEval.check .five) 1344 4 = true := by decide +kernel
private theorem five1348 : run (JointEval.check .five) 1348 4 = true := by decide +kernel
private theorem five1352 : run (JointEval.check .five) 1352 4 = true := by decide +kernel
private theorem five1356 : run (JointEval.check .five) 1356 4 = true := by decide +kernel
private theorem five1360 : run (JointEval.check .five) 1360 4 = true := by decide +kernel
private theorem five1364 : run (JointEval.check .five) 1364 4 = true := by decide +kernel
private theorem five1368 : run (JointEval.check .five) 1368 4 = true := by decide +kernel
private theorem five1372 : run (JointEval.check .five) 1372 4 = true := by decide +kernel
private theorem five1376 : run (JointEval.check .five) 1376 4 = true := by decide +kernel
private theorem five1380 : run (JointEval.check .five) 1380 4 = true := by decide +kernel
private theorem five1384 : run (JointEval.check .five) 1384 4 = true := by decide +kernel
private theorem five1388 : run (JointEval.check .five) 1388 4 = true := by decide +kernel
private theorem five1392 : run (JointEval.check .five) 1392 4 = true := by decide +kernel
private theorem five1396 : run (JointEval.check .five) 1396 4 = true := by decide +kernel
private theorem five1400 : run (JointEval.check .five) 1400 4 = true := by decide +kernel
private theorem five1404 : run (JointEval.check .five) 1404 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 1280 1408 := (join (join (join (join (join (sound five1280) (sound five1284)) (join (sound five1288) (sound five1292))) (join (join (sound five1296) (sound five1300)) (join (sound five1304) (sound five1308)))) (join (join (join (sound five1312) (sound five1316)) (join (sound five1320) (sound five1324))) (join (join (sound five1328) (sound five1332)) (join (sound five1336) (sound five1340))))) (join (join (join (join (sound five1344) (sound five1348)) (join (sound five1352) (sound five1356))) (join (join (sound five1360) (sound five1364)) (join (sound five1368) (sound five1372)))) (join (join (join (sound five1376) (sound five1380)) (join (sound five1384) (sound five1388))) (join (join (sound five1392) (sound five1396)) (join (sound five1400) (sound five1404))))))
end TuranK4Minus.JointShapeChecks7.B10
