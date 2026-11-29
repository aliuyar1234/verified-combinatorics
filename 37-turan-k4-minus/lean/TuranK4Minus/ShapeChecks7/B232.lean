import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B232
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five22272 : run (FastGram.check) 22272 4 = true := by decide +kernel
private theorem five22276 : run (FastGram.check) 22276 4 = true := by decide +kernel
private theorem five22280 : run (FastGram.check) 22280 4 = true := by decide +kernel
private theorem five22284 : run (FastGram.check) 22284 4 = true := by decide +kernel
private theorem five22288 : run (FastGram.check) 22288 4 = true := by decide +kernel
private theorem five22292 : run (FastGram.check) 22292 4 = true := by decide +kernel
private theorem five22296 : run (FastGram.check) 22296 4 = true := by decide +kernel
private theorem five22300 : run (FastGram.check) 22300 4 = true := by decide +kernel
private theorem five22304 : run (FastGram.check) 22304 4 = true := by decide +kernel
private theorem five22308 : run (FastGram.check) 22308 4 = true := by decide +kernel
private theorem five22312 : run (FastGram.check) 22312 4 = true := by decide +kernel
private theorem five22316 : run (FastGram.check) 22316 4 = true := by decide +kernel
private theorem five22320 : run (FastGram.check) 22320 4 = true := by decide +kernel
private theorem five22324 : run (FastGram.check) 22324 4 = true := by decide +kernel
private theorem five22328 : run (FastGram.check) 22328 4 = true := by decide +kernel
private theorem five22332 : run (FastGram.check) 22332 4 = true := by decide +kernel
private theorem five22336 : run (FastGram.check) 22336 4 = true := by decide +kernel
private theorem five22340 : run (FastGram.check) 22340 4 = true := by decide +kernel
private theorem five22344 : run (FastGram.check) 22344 4 = true := by decide +kernel
private theorem five22348 : run (FastGram.check) 22348 4 = true := by decide +kernel
private theorem five22352 : run (FastGram.check) 22352 4 = true := by decide +kernel
private theorem five22356 : run (FastGram.check) 22356 4 = true := by decide +kernel
private theorem five22360 : run (FastGram.check) 22360 4 = true := by decide +kernel
private theorem five22364 : run (FastGram.check) 22364 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 22272 22368 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five22272) (join (sound five22276) (sound five22280))) (join (sound five22284) (join (sound five22288) (sound five22292)))) (join (join (sound five22296) (join (sound five22300) (sound five22304))) (join (sound five22308) (join (sound five22312) (sound five22316))))) (join (join (join (sound five22320) (join (sound five22324) (sound five22328))) (join (sound five22332) (join (sound five22336) (sound five22340)))) (join (join (sound five22344) (join (sound five22348) (sound five22352))) (join (sound five22356) (join (sound five22360) (sound five22364)))))) : Span (FastGram.check) 22272 22368) i lo hi
end TuranK4Minus.ShapeChecks7.B232
