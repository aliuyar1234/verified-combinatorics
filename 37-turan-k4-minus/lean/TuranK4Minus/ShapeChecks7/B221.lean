import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B221
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five21216 : run (FastGram.check) 21216 4 = true := by decide +kernel
private theorem five21220 : run (FastGram.check) 21220 4 = true := by decide +kernel
private theorem five21224 : run (FastGram.check) 21224 4 = true := by decide +kernel
private theorem five21228 : run (FastGram.check) 21228 4 = true := by decide +kernel
private theorem five21232 : run (FastGram.check) 21232 4 = true := by decide +kernel
private theorem five21236 : run (FastGram.check) 21236 4 = true := by decide +kernel
private theorem five21240 : run (FastGram.check) 21240 4 = true := by decide +kernel
private theorem five21244 : run (FastGram.check) 21244 4 = true := by decide +kernel
private theorem five21248 : run (FastGram.check) 21248 4 = true := by decide +kernel
private theorem five21252 : run (FastGram.check) 21252 4 = true := by decide +kernel
private theorem five21256 : run (FastGram.check) 21256 4 = true := by decide +kernel
private theorem five21260 : run (FastGram.check) 21260 4 = true := by decide +kernel
private theorem five21264 : run (FastGram.check) 21264 4 = true := by decide +kernel
private theorem five21268 : run (FastGram.check) 21268 4 = true := by decide +kernel
private theorem five21272 : run (FastGram.check) 21272 4 = true := by decide +kernel
private theorem five21276 : run (FastGram.check) 21276 4 = true := by decide +kernel
private theorem five21280 : run (FastGram.check) 21280 4 = true := by decide +kernel
private theorem five21284 : run (FastGram.check) 21284 4 = true := by decide +kernel
private theorem five21288 : run (FastGram.check) 21288 4 = true := by decide +kernel
private theorem five21292 : run (FastGram.check) 21292 4 = true := by decide +kernel
private theorem five21296 : run (FastGram.check) 21296 4 = true := by decide +kernel
private theorem five21300 : run (FastGram.check) 21300 4 = true := by decide +kernel
private theorem five21304 : run (FastGram.check) 21304 4 = true := by decide +kernel
private theorem five21308 : run (FastGram.check) 21308 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 21216 21312 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five21216) (join (sound five21220) (sound five21224))) (join (sound five21228) (join (sound five21232) (sound five21236)))) (join (join (sound five21240) (join (sound five21244) (sound five21248))) (join (sound five21252) (join (sound five21256) (sound five21260))))) (join (join (join (sound five21264) (join (sound five21268) (sound five21272))) (join (sound five21276) (join (sound five21280) (sound five21284)))) (join (join (sound five21288) (join (sound five21292) (sound five21296))) (join (sound five21300) (join (sound five21304) (sound five21308)))))) : Span (FastGram.check) 21216 21312) i lo hi
end TuranK4Minus.ShapeChecks7.B221
