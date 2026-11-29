import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B148
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five14208 : run (FastGram.check) 14208 4 = true := by decide +kernel
private theorem five14212 : run (FastGram.check) 14212 4 = true := by decide +kernel
private theorem five14216 : run (FastGram.check) 14216 4 = true := by decide +kernel
private theorem five14220 : run (FastGram.check) 14220 4 = true := by decide +kernel
private theorem five14224 : run (FastGram.check) 14224 4 = true := by decide +kernel
private theorem five14228 : run (FastGram.check) 14228 4 = true := by decide +kernel
private theorem five14232 : run (FastGram.check) 14232 4 = true := by decide +kernel
private theorem five14236 : run (FastGram.check) 14236 4 = true := by decide +kernel
private theorem five14240 : run (FastGram.check) 14240 4 = true := by decide +kernel
private theorem five14244 : run (FastGram.check) 14244 4 = true := by decide +kernel
private theorem five14248 : run (FastGram.check) 14248 4 = true := by decide +kernel
private theorem five14252 : run (FastGram.check) 14252 4 = true := by decide +kernel
private theorem five14256 : run (FastGram.check) 14256 4 = true := by decide +kernel
private theorem five14260 : run (FastGram.check) 14260 4 = true := by decide +kernel
private theorem five14264 : run (FastGram.check) 14264 4 = true := by decide +kernel
private theorem five14268 : run (FastGram.check) 14268 4 = true := by decide +kernel
private theorem five14272 : run (FastGram.check) 14272 4 = true := by decide +kernel
private theorem five14276 : run (FastGram.check) 14276 4 = true := by decide +kernel
private theorem five14280 : run (FastGram.check) 14280 4 = true := by decide +kernel
private theorem five14284 : run (FastGram.check) 14284 4 = true := by decide +kernel
private theorem five14288 : run (FastGram.check) 14288 4 = true := by decide +kernel
private theorem five14292 : run (FastGram.check) 14292 4 = true := by decide +kernel
private theorem five14296 : run (FastGram.check) 14296 4 = true := by decide +kernel
private theorem five14300 : run (FastGram.check) 14300 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 14208 14304 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five14208) (join (sound five14212) (sound five14216))) (join (sound five14220) (join (sound five14224) (sound five14228)))) (join (join (sound five14232) (join (sound five14236) (sound five14240))) (join (sound five14244) (join (sound five14248) (sound five14252))))) (join (join (join (sound five14256) (join (sound five14260) (sound five14264))) (join (sound five14268) (join (sound five14272) (sound five14276)))) (join (join (sound five14280) (join (sound five14284) (sound five14288))) (join (sound five14292) (join (sound five14296) (sound five14300)))))) : Span (FastGram.check) 14208 14304) i lo hi
end TuranK4Minus.ShapeChecks7.B148
