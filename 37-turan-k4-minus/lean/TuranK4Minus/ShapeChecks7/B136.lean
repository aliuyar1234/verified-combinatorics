import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B136
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five13056 : run (FastGram.check) 13056 4 = true := by decide +kernel
private theorem five13060 : run (FastGram.check) 13060 4 = true := by decide +kernel
private theorem five13064 : run (FastGram.check) 13064 4 = true := by decide +kernel
private theorem five13068 : run (FastGram.check) 13068 4 = true := by decide +kernel
private theorem five13072 : run (FastGram.check) 13072 4 = true := by decide +kernel
private theorem five13076 : run (FastGram.check) 13076 4 = true := by decide +kernel
private theorem five13080 : run (FastGram.check) 13080 4 = true := by decide +kernel
private theorem five13084 : run (FastGram.check) 13084 4 = true := by decide +kernel
private theorem five13088 : run (FastGram.check) 13088 4 = true := by decide +kernel
private theorem five13092 : run (FastGram.check) 13092 4 = true := by decide +kernel
private theorem five13096 : run (FastGram.check) 13096 4 = true := by decide +kernel
private theorem five13100 : run (FastGram.check) 13100 4 = true := by decide +kernel
private theorem five13104 : run (FastGram.check) 13104 4 = true := by decide +kernel
private theorem five13108 : run (FastGram.check) 13108 4 = true := by decide +kernel
private theorem five13112 : run (FastGram.check) 13112 4 = true := by decide +kernel
private theorem five13116 : run (FastGram.check) 13116 4 = true := by decide +kernel
private theorem five13120 : run (FastGram.check) 13120 4 = true := by decide +kernel
private theorem five13124 : run (FastGram.check) 13124 4 = true := by decide +kernel
private theorem five13128 : run (FastGram.check) 13128 4 = true := by decide +kernel
private theorem five13132 : run (FastGram.check) 13132 4 = true := by decide +kernel
private theorem five13136 : run (FastGram.check) 13136 4 = true := by decide +kernel
private theorem five13140 : run (FastGram.check) 13140 4 = true := by decide +kernel
private theorem five13144 : run (FastGram.check) 13144 4 = true := by decide +kernel
private theorem five13148 : run (FastGram.check) 13148 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 13056 13152 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five13056) (join (sound five13060) (sound five13064))) (join (sound five13068) (join (sound five13072) (sound five13076)))) (join (join (sound five13080) (join (sound five13084) (sound five13088))) (join (sound five13092) (join (sound five13096) (sound five13100))))) (join (join (join (sound five13104) (join (sound five13108) (sound five13112))) (join (sound five13116) (join (sound five13120) (sound five13124)))) (join (join (sound five13128) (join (sound five13132) (sound five13136))) (join (sound five13140) (join (sound five13144) (sound five13148)))))) : Span (FastGram.check) 13056 13152) i lo hi
end TuranK4Minus.ShapeChecks7.B136
