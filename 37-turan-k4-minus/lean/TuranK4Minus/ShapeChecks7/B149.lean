import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B149
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five14304 : run (FastGram.check) 14304 4 = true := by decide +kernel
private theorem five14308 : run (FastGram.check) 14308 4 = true := by decide +kernel
private theorem five14312 : run (FastGram.check) 14312 4 = true := by decide +kernel
private theorem five14316 : run (FastGram.check) 14316 4 = true := by decide +kernel
private theorem five14320 : run (FastGram.check) 14320 4 = true := by decide +kernel
private theorem five14324 : run (FastGram.check) 14324 4 = true := by decide +kernel
private theorem five14328 : run (FastGram.check) 14328 4 = true := by decide +kernel
private theorem five14332 : run (FastGram.check) 14332 4 = true := by decide +kernel
private theorem five14336 : run (FastGram.check) 14336 4 = true := by decide +kernel
private theorem five14340 : run (FastGram.check) 14340 4 = true := by decide +kernel
private theorem five14344 : run (FastGram.check) 14344 4 = true := by decide +kernel
private theorem five14348 : run (FastGram.check) 14348 4 = true := by decide +kernel
private theorem five14352 : run (FastGram.check) 14352 4 = true := by decide +kernel
private theorem five14356 : run (FastGram.check) 14356 4 = true := by decide +kernel
private theorem five14360 : run (FastGram.check) 14360 4 = true := by decide +kernel
private theorem five14364 : run (FastGram.check) 14364 4 = true := by decide +kernel
private theorem five14368 : run (FastGram.check) 14368 4 = true := by decide +kernel
private theorem five14372 : run (FastGram.check) 14372 4 = true := by decide +kernel
private theorem five14376 : run (FastGram.check) 14376 4 = true := by decide +kernel
private theorem five14380 : run (FastGram.check) 14380 4 = true := by decide +kernel
private theorem five14384 : run (FastGram.check) 14384 4 = true := by decide +kernel
private theorem five14388 : run (FastGram.check) 14388 4 = true := by decide +kernel
private theorem five14392 : run (FastGram.check) 14392 4 = true := by decide +kernel
private theorem five14396 : run (FastGram.check) 14396 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 14304 14400 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five14304) (join (sound five14308) (sound five14312))) (join (sound five14316) (join (sound five14320) (sound five14324)))) (join (join (sound five14328) (join (sound five14332) (sound five14336))) (join (sound five14340) (join (sound five14344) (sound five14348))))) (join (join (join (sound five14352) (join (sound five14356) (sound five14360))) (join (sound five14364) (join (sound five14368) (sound five14372)))) (join (join (sound five14376) (join (sound five14380) (sound five14384))) (join (sound five14388) (join (sound five14392) (sound five14396)))))) : Span (FastGram.check) 14304 14400) i lo hi
end TuranK4Minus.ShapeChecks7.B149
