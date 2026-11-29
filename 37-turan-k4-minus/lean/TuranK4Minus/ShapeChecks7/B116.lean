import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B116
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five11136 : run (FastGram.check) 11136 4 = true := by decide +kernel
private theorem five11140 : run (FastGram.check) 11140 4 = true := by decide +kernel
private theorem five11144 : run (FastGram.check) 11144 4 = true := by decide +kernel
private theorem five11148 : run (FastGram.check) 11148 4 = true := by decide +kernel
private theorem five11152 : run (FastGram.check) 11152 4 = true := by decide +kernel
private theorem five11156 : run (FastGram.check) 11156 4 = true := by decide +kernel
private theorem five11160 : run (FastGram.check) 11160 4 = true := by decide +kernel
private theorem five11164 : run (FastGram.check) 11164 4 = true := by decide +kernel
private theorem five11168 : run (FastGram.check) 11168 4 = true := by decide +kernel
private theorem five11172 : run (FastGram.check) 11172 4 = true := by decide +kernel
private theorem five11176 : run (FastGram.check) 11176 4 = true := by decide +kernel
private theorem five11180 : run (FastGram.check) 11180 4 = true := by decide +kernel
private theorem five11184 : run (FastGram.check) 11184 4 = true := by decide +kernel
private theorem five11188 : run (FastGram.check) 11188 4 = true := by decide +kernel
private theorem five11192 : run (FastGram.check) 11192 4 = true := by decide +kernel
private theorem five11196 : run (FastGram.check) 11196 4 = true := by decide +kernel
private theorem five11200 : run (FastGram.check) 11200 4 = true := by decide +kernel
private theorem five11204 : run (FastGram.check) 11204 4 = true := by decide +kernel
private theorem five11208 : run (FastGram.check) 11208 4 = true := by decide +kernel
private theorem five11212 : run (FastGram.check) 11212 4 = true := by decide +kernel
private theorem five11216 : run (FastGram.check) 11216 4 = true := by decide +kernel
private theorem five11220 : run (FastGram.check) 11220 4 = true := by decide +kernel
private theorem five11224 : run (FastGram.check) 11224 4 = true := by decide +kernel
private theorem five11228 : run (FastGram.check) 11228 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 11136 11232 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five11136) (join (sound five11140) (sound five11144))) (join (sound five11148) (join (sound five11152) (sound five11156)))) (join (join (sound five11160) (join (sound five11164) (sound five11168))) (join (sound five11172) (join (sound five11176) (sound five11180))))) (join (join (join (sound five11184) (join (sound five11188) (sound five11192))) (join (sound five11196) (join (sound five11200) (sound five11204)))) (join (join (sound five11208) (join (sound five11212) (sound five11216))) (join (sound five11220) (join (sound five11224) (sound five11228)))))) : Span (FastGram.check) 11136 11232) i lo hi
end TuranK4Minus.ShapeChecks7.B116
