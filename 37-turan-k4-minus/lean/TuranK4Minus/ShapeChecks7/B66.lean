import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B66
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five6336 : run (FastFive.check .five) 6336 4 = true := by decide +kernel
private theorem five6340 : run (FastFive.check .five) 6340 4 = true := by decide +kernel
private theorem five6344 : run (FastFive.check .five) 6344 4 = true := by decide +kernel
private theorem five6348 : run (FastFive.check .five) 6348 4 = true := by decide +kernel
private theorem five6352 : run (FastFive.check .five) 6352 4 = true := by decide +kernel
private theorem five6356 : run (FastFive.check .five) 6356 4 = true := by decide +kernel
private theorem five6360 : run (FastFive.check .five) 6360 4 = true := by decide +kernel
private theorem five6364 : run (FastFive.check .five) 6364 4 = true := by decide +kernel
private theorem five6368 : run (FastFive.check .five) 6368 4 = true := by decide +kernel
private theorem five6372 : run (FastFive.check .five) 6372 4 = true := by decide +kernel
private theorem five6376 : run (FastFive.check .five) 6376 4 = true := by decide +kernel
private theorem five6380 : run (FastFive.check .five) 6380 4 = true := by decide +kernel
private theorem five6384 : run (FastFive.check .five) 6384 4 = true := by decide +kernel
private theorem five6388 : run (FastFive.check .five) 6388 4 = true := by decide +kernel
private theorem five6392 : run (FastFive.check .five) 6392 4 = true := by decide +kernel
private theorem five6396 : run (FastFive.check .five) 6396 4 = true := by decide +kernel
private theorem five6400 : run (FastFive.check .five) 6400 4 = true := by decide +kernel
private theorem five6404 : run (FastFive.check .five) 6404 4 = true := by decide +kernel
private theorem five6408 : run (FastFive.check .five) 6408 4 = true := by decide +kernel
private theorem five6412 : run (FastFive.check .five) 6412 4 = true := by decide +kernel
private theorem five6416 : run (FastFive.check .five) 6416 4 = true := by decide +kernel
private theorem five6420 : run (FastFive.check .five) 6420 4 = true := by decide +kernel
private theorem five6424 : run (FastFive.check .five) 6424 4 = true := by decide +kernel
private theorem five6428 : run (FastFive.check .five) 6428 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 6336 6432 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five6336) (join (sound five6340) (sound five6344))) (join (sound five6348) (join (sound five6352) (sound five6356)))) (join (join (sound five6360) (join (sound five6364) (sound five6368))) (join (sound five6372) (join (sound five6376) (sound five6380))))) (join (join (join (sound five6384) (join (sound five6388) (sound five6392))) (join (sound five6396) (join (sound five6400) (sound five6404)))) (join (join (sound five6408) (join (sound five6412) (sound five6416))) (join (sound five6420) (join (sound five6424) (sound five6428)))))) : Span (FastFive.check .five) 6336 6432) i lo hi
end TuranK4Minus.ShapeChecks7.B66
