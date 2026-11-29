import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B158
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five15168 : run (FastGram.check) 15168 4 = true := by decide +kernel
private theorem five15172 : run (FastGram.check) 15172 4 = true := by decide +kernel
private theorem five15176 : run (FastGram.check) 15176 4 = true := by decide +kernel
private theorem five15180 : run (FastGram.check) 15180 4 = true := by decide +kernel
private theorem five15184 : run (FastGram.check) 15184 4 = true := by decide +kernel
private theorem five15188 : run (FastGram.check) 15188 4 = true := by decide +kernel
private theorem five15192 : run (FastGram.check) 15192 4 = true := by decide +kernel
private theorem five15196 : run (FastGram.check) 15196 4 = true := by decide +kernel
private theorem five15200 : run (FastGram.check) 15200 4 = true := by decide +kernel
private theorem five15204 : run (FastGram.check) 15204 4 = true := by decide +kernel
private theorem five15208 : run (FastGram.check) 15208 4 = true := by decide +kernel
private theorem five15212 : run (FastGram.check) 15212 4 = true := by decide +kernel
private theorem five15216 : run (FastGram.check) 15216 4 = true := by decide +kernel
private theorem five15220 : run (FastGram.check) 15220 4 = true := by decide +kernel
private theorem five15224 : run (FastGram.check) 15224 4 = true := by decide +kernel
private theorem five15228 : run (FastGram.check) 15228 4 = true := by decide +kernel
private theorem five15232 : run (FastGram.check) 15232 4 = true := by decide +kernel
private theorem five15236 : run (FastGram.check) 15236 4 = true := by decide +kernel
private theorem five15240 : run (FastGram.check) 15240 4 = true := by decide +kernel
private theorem five15244 : run (FastGram.check) 15244 4 = true := by decide +kernel
private theorem five15248 : run (FastGram.check) 15248 4 = true := by decide +kernel
private theorem five15252 : run (FastGram.check) 15252 4 = true := by decide +kernel
private theorem five15256 : run (FastGram.check) 15256 4 = true := by decide +kernel
private theorem five15260 : run (FastGram.check) 15260 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 15168 15264 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five15168) (join (sound five15172) (sound five15176))) (join (sound five15180) (join (sound five15184) (sound five15188)))) (join (join (sound five15192) (join (sound five15196) (sound five15200))) (join (sound five15204) (join (sound five15208) (sound five15212))))) (join (join (join (sound five15216) (join (sound five15220) (sound five15224))) (join (sound five15228) (join (sound five15232) (sound five15236)))) (join (join (sound five15240) (join (sound five15244) (sound five15248))) (join (sound five15252) (join (sound five15256) (sound five15260)))))) : Span (FastGram.check) 15168 15264) i lo hi
end TuranK4Minus.ShapeChecks7.B158
