import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B107
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five10272 : run (FastGram.check) 10272 4 = true := by decide +kernel
private theorem five10276 : run (FastGram.check) 10276 4 = true := by decide +kernel
private theorem five10280 : run (FastGram.check) 10280 4 = true := by decide +kernel
private theorem five10284 : run (FastGram.check) 10284 4 = true := by decide +kernel
private theorem five10288 : run (FastGram.check) 10288 4 = true := by decide +kernel
private theorem five10292 : run (FastGram.check) 10292 4 = true := by decide +kernel
private theorem five10296 : run (FastGram.check) 10296 4 = true := by decide +kernel
private theorem five10300 : run (FastGram.check) 10300 4 = true := by decide +kernel
private theorem five10304 : run (FastGram.check) 10304 4 = true := by decide +kernel
private theorem five10308 : run (FastGram.check) 10308 4 = true := by decide +kernel
private theorem five10312 : run (FastGram.check) 10312 4 = true := by decide +kernel
private theorem five10316 : run (FastGram.check) 10316 4 = true := by decide +kernel
private theorem five10320 : run (FastGram.check) 10320 4 = true := by decide +kernel
private theorem five10324 : run (FastGram.check) 10324 4 = true := by decide +kernel
private theorem five10328 : run (FastGram.check) 10328 4 = true := by decide +kernel
private theorem five10332 : run (FastGram.check) 10332 4 = true := by decide +kernel
private theorem five10336 : run (FastGram.check) 10336 4 = true := by decide +kernel
private theorem five10340 : run (FastGram.check) 10340 4 = true := by decide +kernel
private theorem five10344 : run (FastGram.check) 10344 4 = true := by decide +kernel
private theorem five10348 : run (FastGram.check) 10348 4 = true := by decide +kernel
private theorem five10352 : run (FastGram.check) 10352 4 = true := by decide +kernel
private theorem five10356 : run (FastGram.check) 10356 4 = true := by decide +kernel
private theorem five10360 : run (FastGram.check) 10360 4 = true := by decide +kernel
private theorem five10364 : run (FastGram.check) 10364 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 10272 10368 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five10272) (join (sound five10276) (sound five10280))) (join (sound five10284) (join (sound five10288) (sound five10292)))) (join (join (sound five10296) (join (sound five10300) (sound five10304))) (join (sound five10308) (join (sound five10312) (sound five10316))))) (join (join (join (sound five10320) (join (sound five10324) (sound five10328))) (join (sound five10332) (join (sound five10336) (sound five10340)))) (join (join (sound five10344) (join (sound five10348) (sound five10352))) (join (sound five10356) (join (sound five10360) (sound five10364)))))) : Span (FastGram.check) 10272 10368) i lo hi
end TuranK4Minus.ShapeChecks7.B107
