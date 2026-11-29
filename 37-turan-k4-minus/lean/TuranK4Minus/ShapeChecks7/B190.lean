import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B190
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five18240 : run (FastGram.check) 18240 4 = true := by decide +kernel
private theorem five18244 : run (FastGram.check) 18244 4 = true := by decide +kernel
private theorem five18248 : run (FastGram.check) 18248 4 = true := by decide +kernel
private theorem five18252 : run (FastGram.check) 18252 4 = true := by decide +kernel
private theorem five18256 : run (FastGram.check) 18256 4 = true := by decide +kernel
private theorem five18260 : run (FastGram.check) 18260 4 = true := by decide +kernel
private theorem five18264 : run (FastGram.check) 18264 4 = true := by decide +kernel
private theorem five18268 : run (FastGram.check) 18268 4 = true := by decide +kernel
private theorem five18272 : run (FastGram.check) 18272 4 = true := by decide +kernel
private theorem five18276 : run (FastGram.check) 18276 4 = true := by decide +kernel
private theorem five18280 : run (FastGram.check) 18280 4 = true := by decide +kernel
private theorem five18284 : run (FastGram.check) 18284 4 = true := by decide +kernel
private theorem five18288 : run (FastGram.check) 18288 4 = true := by decide +kernel
private theorem five18292 : run (FastGram.check) 18292 4 = true := by decide +kernel
private theorem five18296 : run (FastGram.check) 18296 4 = true := by decide +kernel
private theorem five18300 : run (FastGram.check) 18300 4 = true := by decide +kernel
private theorem five18304 : run (FastGram.check) 18304 4 = true := by decide +kernel
private theorem five18308 : run (FastGram.check) 18308 4 = true := by decide +kernel
private theorem five18312 : run (FastGram.check) 18312 4 = true := by decide +kernel
private theorem five18316 : run (FastGram.check) 18316 4 = true := by decide +kernel
private theorem five18320 : run (FastGram.check) 18320 4 = true := by decide +kernel
private theorem five18324 : run (FastGram.check) 18324 4 = true := by decide +kernel
private theorem five18328 : run (FastGram.check) 18328 4 = true := by decide +kernel
private theorem five18332 : run (FastGram.check) 18332 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 18240 18336 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five18240) (join (sound five18244) (sound five18248))) (join (sound five18252) (join (sound five18256) (sound five18260)))) (join (join (sound five18264) (join (sound five18268) (sound five18272))) (join (sound five18276) (join (sound five18280) (sound five18284))))) (join (join (join (sound five18288) (join (sound five18292) (sound five18296))) (join (sound five18300) (join (sound five18304) (sound five18308)))) (join (join (sound five18312) (join (sound five18316) (sound five18320))) (join (sound five18324) (join (sound five18328) (sound five18332)))))) : Span (FastGram.check) 18240 18336) i lo hi
end TuranK4Minus.ShapeChecks7.B190
