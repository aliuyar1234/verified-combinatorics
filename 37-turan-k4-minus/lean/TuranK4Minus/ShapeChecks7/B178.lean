import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B178
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five17088 : run (FastGram.check) 17088 4 = true := by decide +kernel
private theorem five17092 : run (FastGram.check) 17092 4 = true := by decide +kernel
private theorem five17096 : run (FastGram.check) 17096 4 = true := by decide +kernel
private theorem five17100 : run (FastGram.check) 17100 4 = true := by decide +kernel
private theorem five17104 : run (FastGram.check) 17104 4 = true := by decide +kernel
private theorem five17108 : run (FastGram.check) 17108 4 = true := by decide +kernel
private theorem five17112 : run (FastGram.check) 17112 4 = true := by decide +kernel
private theorem five17116 : run (FastGram.check) 17116 4 = true := by decide +kernel
private theorem five17120 : run (FastGram.check) 17120 4 = true := by decide +kernel
private theorem five17124 : run (FastGram.check) 17124 4 = true := by decide +kernel
private theorem five17128 : run (FastGram.check) 17128 4 = true := by decide +kernel
private theorem five17132 : run (FastGram.check) 17132 4 = true := by decide +kernel
private theorem five17136 : run (FastGram.check) 17136 4 = true := by decide +kernel
private theorem five17140 : run (FastGram.check) 17140 4 = true := by decide +kernel
private theorem five17144 : run (FastGram.check) 17144 4 = true := by decide +kernel
private theorem five17148 : run (FastGram.check) 17148 4 = true := by decide +kernel
private theorem five17152 : run (FastGram.check) 17152 4 = true := by decide +kernel
private theorem five17156 : run (FastGram.check) 17156 4 = true := by decide +kernel
private theorem five17160 : run (FastGram.check) 17160 4 = true := by decide +kernel
private theorem five17164 : run (FastGram.check) 17164 4 = true := by decide +kernel
private theorem five17168 : run (FastGram.check) 17168 4 = true := by decide +kernel
private theorem five17172 : run (FastGram.check) 17172 4 = true := by decide +kernel
private theorem five17176 : run (FastGram.check) 17176 4 = true := by decide +kernel
private theorem five17180 : run (FastGram.check) 17180 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 17088 17184 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five17088) (join (sound five17092) (sound five17096))) (join (sound five17100) (join (sound five17104) (sound five17108)))) (join (join (sound five17112) (join (sound five17116) (sound five17120))) (join (sound five17124) (join (sound five17128) (sound five17132))))) (join (join (join (sound five17136) (join (sound five17140) (sound five17144))) (join (sound five17148) (join (sound five17152) (sound five17156)))) (join (join (sound five17160) (join (sound five17164) (sound five17168))) (join (sound five17172) (join (sound five17176) (sound five17180)))))) : Span (FastGram.check) 17088 17184) i lo hi
end TuranK4Minus.ShapeChecks7.B178
