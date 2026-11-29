import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B147
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five14112 : run (FastGram.check) 14112 4 = true := by decide +kernel
private theorem five14116 : run (FastGram.check) 14116 4 = true := by decide +kernel
private theorem five14120 : run (FastGram.check) 14120 4 = true := by decide +kernel
private theorem five14124 : run (FastGram.check) 14124 4 = true := by decide +kernel
private theorem five14128 : run (FastGram.check) 14128 4 = true := by decide +kernel
private theorem five14132 : run (FastGram.check) 14132 4 = true := by decide +kernel
private theorem five14136 : run (FastGram.check) 14136 4 = true := by decide +kernel
private theorem five14140 : run (FastGram.check) 14140 4 = true := by decide +kernel
private theorem five14144 : run (FastGram.check) 14144 4 = true := by decide +kernel
private theorem five14148 : run (FastGram.check) 14148 4 = true := by decide +kernel
private theorem five14152 : run (FastGram.check) 14152 4 = true := by decide +kernel
private theorem five14156 : run (FastGram.check) 14156 4 = true := by decide +kernel
private theorem five14160 : run (FastGram.check) 14160 4 = true := by decide +kernel
private theorem five14164 : run (FastGram.check) 14164 4 = true := by decide +kernel
private theorem five14168 : run (FastGram.check) 14168 4 = true := by decide +kernel
private theorem five14172 : run (FastGram.check) 14172 4 = true := by decide +kernel
private theorem five14176 : run (FastGram.check) 14176 4 = true := by decide +kernel
private theorem five14180 : run (FastGram.check) 14180 4 = true := by decide +kernel
private theorem five14184 : run (FastGram.check) 14184 4 = true := by decide +kernel
private theorem five14188 : run (FastGram.check) 14188 4 = true := by decide +kernel
private theorem five14192 : run (FastGram.check) 14192 4 = true := by decide +kernel
private theorem five14196 : run (FastGram.check) 14196 4 = true := by decide +kernel
private theorem five14200 : run (FastGram.check) 14200 4 = true := by decide +kernel
private theorem five14204 : run (FastGram.check) 14204 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 14112 14208 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five14112) (join (sound five14116) (sound five14120))) (join (sound five14124) (join (sound five14128) (sound five14132)))) (join (join (sound five14136) (join (sound five14140) (sound five14144))) (join (sound five14148) (join (sound five14152) (sound five14156))))) (join (join (join (sound five14160) (join (sound five14164) (sound five14168))) (join (sound five14172) (join (sound five14176) (sound five14180)))) (join (join (sound five14184) (join (sound five14188) (sound five14192))) (join (sound five14196) (join (sound five14200) (sound five14204)))))) : Span (FastGram.check) 14112 14208) i lo hi
end TuranK4Minus.ShapeChecks7.B147
