import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B138
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five13248 : run (FastGram.check) 13248 4 = true := by decide +kernel
private theorem five13252 : run (FastGram.check) 13252 4 = true := by decide +kernel
private theorem five13256 : run (FastGram.check) 13256 4 = true := by decide +kernel
private theorem five13260 : run (FastGram.check) 13260 4 = true := by decide +kernel
private theorem five13264 : run (FastGram.check) 13264 4 = true := by decide +kernel
private theorem five13268 : run (FastGram.check) 13268 4 = true := by decide +kernel
private theorem five13272 : run (FastGram.check) 13272 4 = true := by decide +kernel
private theorem five13276 : run (FastGram.check) 13276 4 = true := by decide +kernel
private theorem five13280 : run (FastGram.check) 13280 4 = true := by decide +kernel
private theorem five13284 : run (FastGram.check) 13284 4 = true := by decide +kernel
private theorem five13288 : run (FastGram.check) 13288 4 = true := by decide +kernel
private theorem five13292 : run (FastGram.check) 13292 4 = true := by decide +kernel
private theorem five13296 : run (FastGram.check) 13296 4 = true := by decide +kernel
private theorem five13300 : run (FastGram.check) 13300 4 = true := by decide +kernel
private theorem five13304 : run (FastGram.check) 13304 4 = true := by decide +kernel
private theorem five13308 : run (FastGram.check) 13308 4 = true := by decide +kernel
private theorem five13312 : run (FastGram.check) 13312 4 = true := by decide +kernel
private theorem five13316 : run (FastGram.check) 13316 4 = true := by decide +kernel
private theorem five13320 : run (FastGram.check) 13320 4 = true := by decide +kernel
private theorem five13324 : run (FastGram.check) 13324 4 = true := by decide +kernel
private theorem five13328 : run (FastGram.check) 13328 4 = true := by decide +kernel
private theorem five13332 : run (FastGram.check) 13332 4 = true := by decide +kernel
private theorem five13336 : run (FastGram.check) 13336 4 = true := by decide +kernel
private theorem five13340 : run (FastGram.check) 13340 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 13248 13344 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five13248) (join (sound five13252) (sound five13256))) (join (sound five13260) (join (sound five13264) (sound five13268)))) (join (join (sound five13272) (join (sound five13276) (sound five13280))) (join (sound five13284) (join (sound five13288) (sound five13292))))) (join (join (join (sound five13296) (join (sound five13300) (sound five13304))) (join (sound five13308) (join (sound five13312) (sound five13316)))) (join (join (sound five13320) (join (sound five13324) (sound five13328))) (join (sound five13332) (join (sound five13336) (sound five13340)))))) : Span (FastGram.check) 13248 13344) i lo hi
end TuranK4Minus.ShapeChecks7.B138
