import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B201
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five19296 : run (FastGram.check) 19296 4 = true := by decide +kernel
private theorem five19300 : run (FastGram.check) 19300 4 = true := by decide +kernel
private theorem five19304 : run (FastGram.check) 19304 4 = true := by decide +kernel
private theorem five19308 : run (FastGram.check) 19308 4 = true := by decide +kernel
private theorem five19312 : run (FastGram.check) 19312 4 = true := by decide +kernel
private theorem five19316 : run (FastGram.check) 19316 4 = true := by decide +kernel
private theorem five19320 : run (FastGram.check) 19320 4 = true := by decide +kernel
private theorem five19324 : run (FastGram.check) 19324 4 = true := by decide +kernel
private theorem five19328 : run (FastGram.check) 19328 4 = true := by decide +kernel
private theorem five19332 : run (FastGram.check) 19332 4 = true := by decide +kernel
private theorem five19336 : run (FastGram.check) 19336 4 = true := by decide +kernel
private theorem five19340 : run (FastGram.check) 19340 4 = true := by decide +kernel
private theorem five19344 : run (FastGram.check) 19344 4 = true := by decide +kernel
private theorem five19348 : run (FastGram.check) 19348 4 = true := by decide +kernel
private theorem five19352 : run (FastGram.check) 19352 4 = true := by decide +kernel
private theorem five19356 : run (FastGram.check) 19356 4 = true := by decide +kernel
private theorem five19360 : run (FastGram.check) 19360 4 = true := by decide +kernel
private theorem five19364 : run (FastGram.check) 19364 4 = true := by decide +kernel
private theorem five19368 : run (FastGram.check) 19368 4 = true := by decide +kernel
private theorem five19372 : run (FastGram.check) 19372 4 = true := by decide +kernel
private theorem five19376 : run (FastGram.check) 19376 4 = true := by decide +kernel
private theorem five19380 : run (FastGram.check) 19380 4 = true := by decide +kernel
private theorem five19384 : run (FastGram.check) 19384 4 = true := by decide +kernel
private theorem five19388 : run (FastGram.check) 19388 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 19296 19392 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five19296) (join (sound five19300) (sound five19304))) (join (sound five19308) (join (sound five19312) (sound five19316)))) (join (join (sound five19320) (join (sound five19324) (sound five19328))) (join (sound five19332) (join (sound five19336) (sound five19340))))) (join (join (join (sound five19344) (join (sound five19348) (sound five19352))) (join (sound five19356) (join (sound five19360) (sound five19364)))) (join (join (sound five19368) (join (sound five19372) (sound five19376))) (join (sound five19380) (join (sound five19384) (sound five19388)))))) : Span (FastGram.check) 19296 19392) i lo hi
end TuranK4Minus.ShapeChecks7.B201
