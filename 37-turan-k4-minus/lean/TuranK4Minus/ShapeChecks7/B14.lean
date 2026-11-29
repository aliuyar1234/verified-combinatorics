import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B14
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five1344 : run (FastFive.check .five) 1344 4 = true := by decide +kernel
private theorem five1348 : run (FastFive.check .five) 1348 4 = true := by decide +kernel
private theorem five1352 : run (FastFive.check .five) 1352 4 = true := by decide +kernel
private theorem five1356 : run (FastFive.check .five) 1356 4 = true := by decide +kernel
private theorem five1360 : run (FastFive.check .five) 1360 4 = true := by decide +kernel
private theorem five1364 : run (FastFive.check .five) 1364 4 = true := by decide +kernel
private theorem five1368 : run (FastFive.check .five) 1368 4 = true := by decide +kernel
private theorem five1372 : run (FastFive.check .five) 1372 4 = true := by decide +kernel
private theorem five1376 : run (FastFive.check .five) 1376 4 = true := by decide +kernel
private theorem five1380 : run (FastFive.check .five) 1380 4 = true := by decide +kernel
private theorem five1384 : run (FastFive.check .five) 1384 4 = true := by decide +kernel
private theorem five1388 : run (FastFive.check .five) 1388 4 = true := by decide +kernel
private theorem five1392 : run (FastFive.check .five) 1392 4 = true := by decide +kernel
private theorem five1396 : run (FastFive.check .five) 1396 4 = true := by decide +kernel
private theorem five1400 : run (FastFive.check .five) 1400 4 = true := by decide +kernel
private theorem five1404 : run (FastFive.check .five) 1404 4 = true := by decide +kernel
private theorem five1408 : run (FastFive.check .five) 1408 4 = true := by decide +kernel
private theorem five1412 : run (FastFive.check .five) 1412 4 = true := by decide +kernel
private theorem five1416 : run (FastFive.check .five) 1416 4 = true := by decide +kernel
private theorem five1420 : run (FastFive.check .five) 1420 4 = true := by decide +kernel
private theorem five1424 : run (FastFive.check .five) 1424 4 = true := by decide +kernel
private theorem five1428 : run (FastFive.check .five) 1428 4 = true := by decide +kernel
private theorem five1432 : run (FastFive.check .five) 1432 4 = true := by decide +kernel
private theorem five1436 : run (FastFive.check .five) 1436 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 1344 1440 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five1344) (join (sound five1348) (sound five1352))) (join (sound five1356) (join (sound five1360) (sound five1364)))) (join (join (sound five1368) (join (sound five1372) (sound five1376))) (join (sound five1380) (join (sound five1384) (sound five1388))))) (join (join (join (sound five1392) (join (sound five1396) (sound five1400))) (join (sound five1404) (join (sound five1408) (sound five1412)))) (join (join (sound five1416) (join (sound five1420) (sound five1424))) (join (sound five1428) (join (sound five1432) (sound five1436)))))) : Span (FastFive.check .five) 1344 1440) i lo hi
end TuranK4Minus.ShapeChecks7.B14
