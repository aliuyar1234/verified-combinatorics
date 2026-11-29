import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B191
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five18336 : run (FastGram.check) 18336 4 = true := by decide +kernel
private theorem five18340 : run (FastGram.check) 18340 4 = true := by decide +kernel
private theorem five18344 : run (FastGram.check) 18344 4 = true := by decide +kernel
private theorem five18348 : run (FastGram.check) 18348 4 = true := by decide +kernel
private theorem five18352 : run (FastGram.check) 18352 4 = true := by decide +kernel
private theorem five18356 : run (FastGram.check) 18356 4 = true := by decide +kernel
private theorem five18360 : run (FastGram.check) 18360 4 = true := by decide +kernel
private theorem five18364 : run (FastGram.check) 18364 4 = true := by decide +kernel
private theorem five18368 : run (FastGram.check) 18368 4 = true := by decide +kernel
private theorem five18372 : run (FastGram.check) 18372 4 = true := by decide +kernel
private theorem five18376 : run (FastGram.check) 18376 4 = true := by decide +kernel
private theorem five18380 : run (FastGram.check) 18380 4 = true := by decide +kernel
private theorem five18384 : run (FastGram.check) 18384 4 = true := by decide +kernel
private theorem five18388 : run (FastGram.check) 18388 4 = true := by decide +kernel
private theorem five18392 : run (FastGram.check) 18392 4 = true := by decide +kernel
private theorem five18396 : run (FastGram.check) 18396 4 = true := by decide +kernel
private theorem five18400 : run (FastGram.check) 18400 4 = true := by decide +kernel
private theorem five18404 : run (FastGram.check) 18404 4 = true := by decide +kernel
private theorem five18408 : run (FastGram.check) 18408 4 = true := by decide +kernel
private theorem five18412 : run (FastGram.check) 18412 4 = true := by decide +kernel
private theorem five18416 : run (FastGram.check) 18416 4 = true := by decide +kernel
private theorem five18420 : run (FastGram.check) 18420 4 = true := by decide +kernel
private theorem five18424 : run (FastGram.check) 18424 4 = true := by decide +kernel
private theorem five18428 : run (FastGram.check) 18428 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 18336 18432 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five18336) (join (sound five18340) (sound five18344))) (join (sound five18348) (join (sound five18352) (sound five18356)))) (join (join (sound five18360) (join (sound five18364) (sound five18368))) (join (sound five18372) (join (sound five18376) (sound five18380))))) (join (join (join (sound five18384) (join (sound five18388) (sound five18392))) (join (sound five18396) (join (sound five18400) (sound five18404)))) (join (join (sound five18408) (join (sound five18412) (sound five18416))) (join (sound five18420) (join (sound five18424) (sound five18428)))))) : Span (FastGram.check) 18336 18432) i lo hi
end TuranK4Minus.ShapeChecks7.B191
