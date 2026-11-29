import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B55
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five5280 : run (FastFive.check .five) 5280 4 = true := by decide +kernel
private theorem five5284 : run (FastFive.check .five) 5284 4 = true := by decide +kernel
private theorem five5288 : run (FastFive.check .five) 5288 4 = true := by decide +kernel
private theorem five5292 : run (FastFive.check .five) 5292 4 = true := by decide +kernel
private theorem five5296 : run (FastFive.check .five) 5296 4 = true := by decide +kernel
private theorem five5300 : run (FastFive.check .five) 5300 4 = true := by decide +kernel
private theorem five5304 : run (FastFive.check .five) 5304 4 = true := by decide +kernel
private theorem five5308 : run (FastFive.check .five) 5308 4 = true := by decide +kernel
private theorem five5312 : run (FastFive.check .five) 5312 4 = true := by decide +kernel
private theorem five5316 : run (FastFive.check .five) 5316 4 = true := by decide +kernel
private theorem five5320 : run (FastFive.check .five) 5320 4 = true := by decide +kernel
private theorem five5324 : run (FastFive.check .five) 5324 4 = true := by decide +kernel
private theorem five5328 : run (FastFive.check .five) 5328 4 = true := by decide +kernel
private theorem five5332 : run (FastFive.check .five) 5332 4 = true := by decide +kernel
private theorem five5336 : run (FastFive.check .five) 5336 4 = true := by decide +kernel
private theorem five5340 : run (FastFive.check .five) 5340 4 = true := by decide +kernel
private theorem five5344 : run (FastFive.check .five) 5344 4 = true := by decide +kernel
private theorem five5348 : run (FastFive.check .five) 5348 4 = true := by decide +kernel
private theorem five5352 : run (FastFive.check .five) 5352 4 = true := by decide +kernel
private theorem five5356 : run (FastFive.check .five) 5356 4 = true := by decide +kernel
private theorem five5360 : run (FastFive.check .five) 5360 4 = true := by decide +kernel
private theorem five5364 : run (FastFive.check .five) 5364 4 = true := by decide +kernel
private theorem five5368 : run (FastFive.check .five) 5368 4 = true := by decide +kernel
private theorem five5372 : run (FastFive.check .five) 5372 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 5280 5376 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five5280) (join (sound five5284) (sound five5288))) (join (sound five5292) (join (sound five5296) (sound five5300)))) (join (join (sound five5304) (join (sound five5308) (sound five5312))) (join (sound five5316) (join (sound five5320) (sound five5324))))) (join (join (join (sound five5328) (join (sound five5332) (sound five5336))) (join (sound five5340) (join (sound five5344) (sound five5348)))) (join (join (sound five5352) (join (sound five5356) (sound five5360))) (join (sound five5364) (join (sound five5368) (sound five5372)))))) : Span (FastFive.check .five) 5280 5376) i lo hi
end TuranK4Minus.ShapeChecks7.B55
