import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B212
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five20352 : run (FastGram.check) 20352 4 = true := by decide +kernel
private theorem five20356 : run (FastGram.check) 20356 4 = true := by decide +kernel
private theorem five20360 : run (FastGram.check) 20360 4 = true := by decide +kernel
private theorem five20364 : run (FastGram.check) 20364 4 = true := by decide +kernel
private theorem five20368 : run (FastGram.check) 20368 4 = true := by decide +kernel
private theorem five20372 : run (FastGram.check) 20372 4 = true := by decide +kernel
private theorem five20376 : run (FastGram.check) 20376 4 = true := by decide +kernel
private theorem five20380 : run (FastGram.check) 20380 4 = true := by decide +kernel
private theorem five20384 : run (FastGram.check) 20384 4 = true := by decide +kernel
private theorem five20388 : run (FastGram.check) 20388 4 = true := by decide +kernel
private theorem five20392 : run (FastGram.check) 20392 4 = true := by decide +kernel
private theorem five20396 : run (FastGram.check) 20396 4 = true := by decide +kernel
private theorem five20400 : run (FastGram.check) 20400 4 = true := by decide +kernel
private theorem five20404 : run (FastGram.check) 20404 4 = true := by decide +kernel
private theorem five20408 : run (FastGram.check) 20408 4 = true := by decide +kernel
private theorem five20412 : run (FastGram.check) 20412 4 = true := by decide +kernel
private theorem five20416 : run (FastGram.check) 20416 4 = true := by decide +kernel
private theorem five20420 : run (FastGram.check) 20420 4 = true := by decide +kernel
private theorem five20424 : run (FastGram.check) 20424 4 = true := by decide +kernel
private theorem five20428 : run (FastGram.check) 20428 4 = true := by decide +kernel
private theorem five20432 : run (FastGram.check) 20432 4 = true := by decide +kernel
private theorem five20436 : run (FastGram.check) 20436 4 = true := by decide +kernel
private theorem five20440 : run (FastGram.check) 20440 4 = true := by decide +kernel
private theorem five20444 : run (FastGram.check) 20444 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 20352 20448 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five20352) (join (sound five20356) (sound five20360))) (join (sound five20364) (join (sound five20368) (sound five20372)))) (join (join (sound five20376) (join (sound five20380) (sound five20384))) (join (sound five20388) (join (sound five20392) (sound five20396))))) (join (join (join (sound five20400) (join (sound five20404) (sound five20408))) (join (sound five20412) (join (sound five20416) (sound five20420)))) (join (join (sound five20424) (join (sound five20428) (sound five20432))) (join (sound five20436) (join (sound five20440) (sound five20444)))))) : Span (FastGram.check) 20352 20448) i lo hi
end TuranK4Minus.ShapeChecks7.B212
