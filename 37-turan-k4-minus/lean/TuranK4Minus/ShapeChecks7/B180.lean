import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B180
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five17280 : run (FastGram.check) 17280 4 = true := by decide +kernel
private theorem five17284 : run (FastGram.check) 17284 4 = true := by decide +kernel
private theorem five17288 : run (FastGram.check) 17288 4 = true := by decide +kernel
private theorem five17292 : run (FastGram.check) 17292 4 = true := by decide +kernel
private theorem five17296 : run (FastGram.check) 17296 4 = true := by decide +kernel
private theorem five17300 : run (FastGram.check) 17300 4 = true := by decide +kernel
private theorem five17304 : run (FastGram.check) 17304 4 = true := by decide +kernel
private theorem five17308 : run (FastGram.check) 17308 4 = true := by decide +kernel
private theorem five17312 : run (FastGram.check) 17312 4 = true := by decide +kernel
private theorem five17316 : run (FastGram.check) 17316 4 = true := by decide +kernel
private theorem five17320 : run (FastGram.check) 17320 4 = true := by decide +kernel
private theorem five17324 : run (FastGram.check) 17324 4 = true := by decide +kernel
private theorem five17328 : run (FastGram.check) 17328 4 = true := by decide +kernel
private theorem five17332 : run (FastGram.check) 17332 4 = true := by decide +kernel
private theorem five17336 : run (FastGram.check) 17336 4 = true := by decide +kernel
private theorem five17340 : run (FastGram.check) 17340 4 = true := by decide +kernel
private theorem five17344 : run (FastGram.check) 17344 4 = true := by decide +kernel
private theorem five17348 : run (FastGram.check) 17348 4 = true := by decide +kernel
private theorem five17352 : run (FastGram.check) 17352 4 = true := by decide +kernel
private theorem five17356 : run (FastGram.check) 17356 4 = true := by decide +kernel
private theorem five17360 : run (FastGram.check) 17360 4 = true := by decide +kernel
private theorem five17364 : run (FastGram.check) 17364 4 = true := by decide +kernel
private theorem five17368 : run (FastGram.check) 17368 4 = true := by decide +kernel
private theorem five17372 : run (FastGram.check) 17372 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 17280 17376 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five17280) (join (sound five17284) (sound five17288))) (join (sound five17292) (join (sound five17296) (sound five17300)))) (join (join (sound five17304) (join (sound five17308) (sound five17312))) (join (sound five17316) (join (sound five17320) (sound five17324))))) (join (join (join (sound five17328) (join (sound five17332) (sound five17336))) (join (sound five17340) (join (sound five17344) (sound five17348)))) (join (join (sound five17352) (join (sound five17356) (sound five17360))) (join (sound five17364) (join (sound five17368) (sound five17372)))))) : Span (FastGram.check) 17280 17376) i lo hi
end TuranK4Minus.ShapeChecks7.B180
