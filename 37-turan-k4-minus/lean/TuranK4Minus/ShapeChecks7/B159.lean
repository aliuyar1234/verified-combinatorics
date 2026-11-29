import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B159
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five15264 : run (FastGram.check) 15264 4 = true := by decide +kernel
private theorem five15268 : run (FastGram.check) 15268 4 = true := by decide +kernel
private theorem five15272 : run (FastGram.check) 15272 4 = true := by decide +kernel
private theorem five15276 : run (FastGram.check) 15276 4 = true := by decide +kernel
private theorem five15280 : run (FastGram.check) 15280 4 = true := by decide +kernel
private theorem five15284 : run (FastGram.check) 15284 4 = true := by decide +kernel
private theorem five15288 : run (FastGram.check) 15288 4 = true := by decide +kernel
private theorem five15292 : run (FastGram.check) 15292 4 = true := by decide +kernel
private theorem five15296 : run (FastGram.check) 15296 4 = true := by decide +kernel
private theorem five15300 : run (FastGram.check) 15300 4 = true := by decide +kernel
private theorem five15304 : run (FastGram.check) 15304 4 = true := by decide +kernel
private theorem five15308 : run (FastGram.check) 15308 4 = true := by decide +kernel
private theorem five15312 : run (FastGram.check) 15312 4 = true := by decide +kernel
private theorem five15316 : run (FastGram.check) 15316 4 = true := by decide +kernel
private theorem five15320 : run (FastGram.check) 15320 4 = true := by decide +kernel
private theorem five15324 : run (FastGram.check) 15324 4 = true := by decide +kernel
private theorem five15328 : run (FastGram.check) 15328 4 = true := by decide +kernel
private theorem five15332 : run (FastGram.check) 15332 4 = true := by decide +kernel
private theorem five15336 : run (FastGram.check) 15336 4 = true := by decide +kernel
private theorem five15340 : run (FastGram.check) 15340 4 = true := by decide +kernel
private theorem five15344 : run (FastGram.check) 15344 4 = true := by decide +kernel
private theorem five15348 : run (FastGram.check) 15348 4 = true := by decide +kernel
private theorem five15352 : run (FastGram.check) 15352 4 = true := by decide +kernel
private theorem five15356 : run (FastGram.check) 15356 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 15264 15360 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five15264) (join (sound five15268) (sound five15272))) (join (sound five15276) (join (sound five15280) (sound five15284)))) (join (join (sound five15288) (join (sound five15292) (sound five15296))) (join (sound five15300) (join (sound five15304) (sound five15308))))) (join (join (join (sound five15312) (join (sound five15316) (sound five15320))) (join (sound five15324) (join (sound five15328) (sound five15332)))) (join (join (sound five15336) (join (sound five15340) (sound five15344))) (join (sound five15348) (join (sound five15352) (sound five15356)))))) : Span (FastGram.check) 15264 15360) i lo hi
end TuranK4Minus.ShapeChecks7.B159
