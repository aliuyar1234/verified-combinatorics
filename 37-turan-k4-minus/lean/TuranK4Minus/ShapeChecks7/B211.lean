import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B211
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five20256 : run (FastGram.check) 20256 4 = true := by decide +kernel
private theorem five20260 : run (FastGram.check) 20260 4 = true := by decide +kernel
private theorem five20264 : run (FastGram.check) 20264 4 = true := by decide +kernel
private theorem five20268 : run (FastGram.check) 20268 4 = true := by decide +kernel
private theorem five20272 : run (FastGram.check) 20272 4 = true := by decide +kernel
private theorem five20276 : run (FastGram.check) 20276 4 = true := by decide +kernel
private theorem five20280 : run (FastGram.check) 20280 4 = true := by decide +kernel
private theorem five20284 : run (FastGram.check) 20284 4 = true := by decide +kernel
private theorem five20288 : run (FastGram.check) 20288 4 = true := by decide +kernel
private theorem five20292 : run (FastGram.check) 20292 4 = true := by decide +kernel
private theorem five20296 : run (FastGram.check) 20296 4 = true := by decide +kernel
private theorem five20300 : run (FastGram.check) 20300 4 = true := by decide +kernel
private theorem five20304 : run (FastGram.check) 20304 4 = true := by decide +kernel
private theorem five20308 : run (FastGram.check) 20308 4 = true := by decide +kernel
private theorem five20312 : run (FastGram.check) 20312 4 = true := by decide +kernel
private theorem five20316 : run (FastGram.check) 20316 4 = true := by decide +kernel
private theorem five20320 : run (FastGram.check) 20320 4 = true := by decide +kernel
private theorem five20324 : run (FastGram.check) 20324 4 = true := by decide +kernel
private theorem five20328 : run (FastGram.check) 20328 4 = true := by decide +kernel
private theorem five20332 : run (FastGram.check) 20332 4 = true := by decide +kernel
private theorem five20336 : run (FastGram.check) 20336 4 = true := by decide +kernel
private theorem five20340 : run (FastGram.check) 20340 4 = true := by decide +kernel
private theorem five20344 : run (FastGram.check) 20344 4 = true := by decide +kernel
private theorem five20348 : run (FastGram.check) 20348 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 20256 20352 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five20256) (join (sound five20260) (sound five20264))) (join (sound five20268) (join (sound five20272) (sound five20276)))) (join (join (sound five20280) (join (sound five20284) (sound five20288))) (join (sound five20292) (join (sound five20296) (sound five20300))))) (join (join (join (sound five20304) (join (sound five20308) (sound five20312))) (join (sound five20316) (join (sound five20320) (sound five20324)))) (join (join (sound five20328) (join (sound five20332) (sound five20336))) (join (sound five20340) (join (sound five20344) (sound five20348)))))) : Span (FastGram.check) 20256 20352) i lo hi
end TuranK4Minus.ShapeChecks7.B211
