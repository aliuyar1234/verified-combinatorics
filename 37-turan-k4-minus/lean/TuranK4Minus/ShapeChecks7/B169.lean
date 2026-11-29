import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B169
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five16224 : run (FastGram.check) 16224 4 = true := by decide +kernel
private theorem five16228 : run (FastGram.check) 16228 4 = true := by decide +kernel
private theorem five16232 : run (FastGram.check) 16232 4 = true := by decide +kernel
private theorem five16236 : run (FastGram.check) 16236 4 = true := by decide +kernel
private theorem five16240 : run (FastGram.check) 16240 4 = true := by decide +kernel
private theorem five16244 : run (FastGram.check) 16244 4 = true := by decide +kernel
private theorem five16248 : run (FastGram.check) 16248 4 = true := by decide +kernel
private theorem five16252 : run (FastGram.check) 16252 4 = true := by decide +kernel
private theorem five16256 : run (FastGram.check) 16256 4 = true := by decide +kernel
private theorem five16260 : run (FastGram.check) 16260 4 = true := by decide +kernel
private theorem five16264 : run (FastGram.check) 16264 4 = true := by decide +kernel
private theorem five16268 : run (FastGram.check) 16268 4 = true := by decide +kernel
private theorem five16272 : run (FastGram.check) 16272 4 = true := by decide +kernel
private theorem five16276 : run (FastGram.check) 16276 4 = true := by decide +kernel
private theorem five16280 : run (FastGram.check) 16280 4 = true := by decide +kernel
private theorem five16284 : run (FastGram.check) 16284 4 = true := by decide +kernel
private theorem five16288 : run (FastGram.check) 16288 4 = true := by decide +kernel
private theorem five16292 : run (FastGram.check) 16292 4 = true := by decide +kernel
private theorem five16296 : run (FastGram.check) 16296 4 = true := by decide +kernel
private theorem five16300 : run (FastGram.check) 16300 4 = true := by decide +kernel
private theorem five16304 : run (FastGram.check) 16304 4 = true := by decide +kernel
private theorem five16308 : run (FastGram.check) 16308 4 = true := by decide +kernel
private theorem five16312 : run (FastGram.check) 16312 4 = true := by decide +kernel
private theorem five16316 : run (FastGram.check) 16316 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 16224 16320 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five16224) (join (sound five16228) (sound five16232))) (join (sound five16236) (join (sound five16240) (sound five16244)))) (join (join (sound five16248) (join (sound five16252) (sound five16256))) (join (sound five16260) (join (sound five16264) (sound five16268))))) (join (join (join (sound five16272) (join (sound five16276) (sound five16280))) (join (sound five16284) (join (sound five16288) (sound five16292)))) (join (join (sound five16296) (join (sound five16300) (sound five16304))) (join (sound five16308) (join (sound five16312) (sound five16316)))))) : Span (FastGram.check) 16224 16320) i lo hi
end TuranK4Minus.ShapeChecks7.B169
