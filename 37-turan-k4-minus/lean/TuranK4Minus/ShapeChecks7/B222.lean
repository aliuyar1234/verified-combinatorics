import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B222
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five21312 : run (FastGram.check) 21312 4 = true := by decide +kernel
private theorem five21316 : run (FastGram.check) 21316 4 = true := by decide +kernel
private theorem five21320 : run (FastGram.check) 21320 4 = true := by decide +kernel
private theorem five21324 : run (FastGram.check) 21324 4 = true := by decide +kernel
private theorem five21328 : run (FastGram.check) 21328 4 = true := by decide +kernel
private theorem five21332 : run (FastGram.check) 21332 4 = true := by decide +kernel
private theorem five21336 : run (FastGram.check) 21336 4 = true := by decide +kernel
private theorem five21340 : run (FastGram.check) 21340 4 = true := by decide +kernel
private theorem five21344 : run (FastGram.check) 21344 4 = true := by decide +kernel
private theorem five21348 : run (FastGram.check) 21348 4 = true := by decide +kernel
private theorem five21352 : run (FastGram.check) 21352 4 = true := by decide +kernel
private theorem five21356 : run (FastGram.check) 21356 4 = true := by decide +kernel
private theorem five21360 : run (FastGram.check) 21360 4 = true := by decide +kernel
private theorem five21364 : run (FastGram.check) 21364 4 = true := by decide +kernel
private theorem five21368 : run (FastGram.check) 21368 4 = true := by decide +kernel
private theorem five21372 : run (FastGram.check) 21372 4 = true := by decide +kernel
private theorem five21376 : run (FastGram.check) 21376 4 = true := by decide +kernel
private theorem five21380 : run (FastGram.check) 21380 4 = true := by decide +kernel
private theorem five21384 : run (FastGram.check) 21384 4 = true := by decide +kernel
private theorem five21388 : run (FastGram.check) 21388 4 = true := by decide +kernel
private theorem five21392 : run (FastGram.check) 21392 4 = true := by decide +kernel
private theorem five21396 : run (FastGram.check) 21396 4 = true := by decide +kernel
private theorem five21400 : run (FastGram.check) 21400 4 = true := by decide +kernel
private theorem five21404 : run (FastGram.check) 21404 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 21312 21408 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five21312) (join (sound five21316) (sound five21320))) (join (sound five21324) (join (sound five21328) (sound five21332)))) (join (join (sound five21336) (join (sound five21340) (sound five21344))) (join (sound five21348) (join (sound five21352) (sound five21356))))) (join (join (join (sound five21360) (join (sound five21364) (sound five21368))) (join (sound five21372) (join (sound five21376) (sound five21380)))) (join (join (sound five21384) (join (sound five21388) (sound five21392))) (join (sound five21396) (join (sound five21400) (sound five21404)))))) : Span (FastGram.check) 21312 21408) i lo hi
end TuranK4Minus.ShapeChecks7.B222
