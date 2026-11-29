import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B117
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five11232 : run (FastGram.check) 11232 4 = true := by decide +kernel
private theorem five11236 : run (FastGram.check) 11236 4 = true := by decide +kernel
private theorem five11240 : run (FastGram.check) 11240 4 = true := by decide +kernel
private theorem five11244 : run (FastGram.check) 11244 4 = true := by decide +kernel
private theorem five11248 : run (FastGram.check) 11248 4 = true := by decide +kernel
private theorem five11252 : run (FastGram.check) 11252 4 = true := by decide +kernel
private theorem five11256 : run (FastGram.check) 11256 4 = true := by decide +kernel
private theorem five11260 : run (FastGram.check) 11260 4 = true := by decide +kernel
private theorem five11264 : run (FastGram.check) 11264 4 = true := by decide +kernel
private theorem five11268 : run (FastGram.check) 11268 4 = true := by decide +kernel
private theorem five11272 : run (FastGram.check) 11272 4 = true := by decide +kernel
private theorem five11276 : run (FastGram.check) 11276 4 = true := by decide +kernel
private theorem five11280 : run (FastGram.check) 11280 4 = true := by decide +kernel
private theorem five11284 : run (FastGram.check) 11284 4 = true := by decide +kernel
private theorem five11288 : run (FastGram.check) 11288 4 = true := by decide +kernel
private theorem five11292 : run (FastGram.check) 11292 4 = true := by decide +kernel
private theorem five11296 : run (FastGram.check) 11296 4 = true := by decide +kernel
private theorem five11300 : run (FastGram.check) 11300 4 = true := by decide +kernel
private theorem five11304 : run (FastGram.check) 11304 4 = true := by decide +kernel
private theorem five11308 : run (FastGram.check) 11308 4 = true := by decide +kernel
private theorem five11312 : run (FastGram.check) 11312 4 = true := by decide +kernel
private theorem five11316 : run (FastGram.check) 11316 4 = true := by decide +kernel
private theorem five11320 : run (FastGram.check) 11320 4 = true := by decide +kernel
private theorem five11324 : run (FastGram.check) 11324 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 11232 11328 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five11232) (join (sound five11236) (sound five11240))) (join (sound five11244) (join (sound five11248) (sound five11252)))) (join (join (sound five11256) (join (sound five11260) (sound five11264))) (join (sound five11268) (join (sound five11272) (sound five11276))))) (join (join (join (sound five11280) (join (sound five11284) (sound five11288))) (join (sound five11292) (join (sound five11296) (sound five11300)))) (join (join (sound five11304) (join (sound five11308) (sound five11312))) (join (sound five11316) (join (sound five11320) (sound five11324)))))) : Span (FastGram.check) 11232 11328) i lo hi
end TuranK4Minus.ShapeChecks7.B117
