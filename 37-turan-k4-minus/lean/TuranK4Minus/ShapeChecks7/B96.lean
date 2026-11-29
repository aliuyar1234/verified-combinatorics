import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B96
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five9216 : run (FastFive.check .five) 9216 4 = true := by decide +kernel
private theorem five9220 : run (FastFive.check .five) 9220 4 = true := by decide +kernel
private theorem five9224 : run (FastFive.check .five) 9224 4 = true := by decide +kernel
private theorem five9228 : run (FastFive.check .five) 9228 4 = true := by decide +kernel
private theorem five9232 : run (FastFive.check .five) 9232 4 = true := by decide +kernel
private theorem five9236 : run (FastFive.check .five) 9236 4 = true := by decide +kernel
private theorem five9240 : run (FastFive.check .five) 9240 4 = true := by decide +kernel
private theorem five9244 : run (FastFive.check .five) 9244 4 = true := by decide +kernel
private theorem five9248 : run (FastFive.check .five) 9248 4 = true := by decide +kernel
private theorem five9252 : run (FastFive.check .five) 9252 4 = true := by decide +kernel
private theorem five9256 : run (FastFive.check .five) 9256 4 = true := by decide +kernel
private theorem five9260 : run (FastFive.check .five) 9260 4 = true := by decide +kernel
private theorem five9264 : run (FastFive.check .five) 9264 4 = true := by decide +kernel
private theorem five9268 : run (FastFive.check .five) 9268 4 = true := by decide +kernel
private theorem five9272 : run (FastFive.check .five) 9272 4 = true := by decide +kernel
private theorem five9276 : run (FastFive.check .five) 9276 4 = true := by decide +kernel
private theorem five9280 : run (FastFive.check .five) 9280 4 = true := by decide +kernel
private theorem five9284 : run (FastFive.check .five) 9284 4 = true := by decide +kernel
private theorem five9288 : run (FastFive.check .five) 9288 4 = true := by decide +kernel
private theorem five9292 : run (FastFive.check .five) 9292 4 = true := by decide +kernel
private theorem five9296 : run (FastFive.check .five) 9296 4 = true := by decide +kernel
private theorem five9300 : run (FastFive.check .five) 9300 4 = true := by decide +kernel
private theorem five9304 : run (FastFive.check .five) 9304 4 = true := by decide +kernel
private theorem five9308 : run (FastFive.check .five) 9308 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 9216 9312 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five9216) (join (sound five9220) (sound five9224))) (join (sound five9228) (join (sound five9232) (sound five9236)))) (join (join (sound five9240) (join (sound five9244) (sound five9248))) (join (sound five9252) (join (sound five9256) (sound five9260))))) (join (join (join (sound five9264) (join (sound five9268) (sound five9272))) (join (sound five9276) (join (sound five9280) (sound five9284)))) (join (join (sound five9288) (join (sound five9292) (sound five9296))) (join (sound five9300) (join (sound five9304) (sound five9308)))))) : Span (FastFive.check .five) 9216 9312) i lo hi
end TuranK4Minus.ShapeChecks7.B96
