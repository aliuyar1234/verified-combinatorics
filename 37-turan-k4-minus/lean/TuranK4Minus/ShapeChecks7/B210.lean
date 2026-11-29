import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B210
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five20160 : run (FastGram.check) 20160 4 = true := by decide +kernel
private theorem five20164 : run (FastGram.check) 20164 4 = true := by decide +kernel
private theorem five20168 : run (FastGram.check) 20168 4 = true := by decide +kernel
private theorem five20172 : run (FastGram.check) 20172 4 = true := by decide +kernel
private theorem five20176 : run (FastGram.check) 20176 4 = true := by decide +kernel
private theorem five20180 : run (FastGram.check) 20180 4 = true := by decide +kernel
private theorem five20184 : run (FastGram.check) 20184 4 = true := by decide +kernel
private theorem five20188 : run (FastGram.check) 20188 4 = true := by decide +kernel
private theorem five20192 : run (FastGram.check) 20192 4 = true := by decide +kernel
private theorem five20196 : run (FastGram.check) 20196 4 = true := by decide +kernel
private theorem five20200 : run (FastGram.check) 20200 4 = true := by decide +kernel
private theorem five20204 : run (FastGram.check) 20204 4 = true := by decide +kernel
private theorem five20208 : run (FastGram.check) 20208 4 = true := by decide +kernel
private theorem five20212 : run (FastGram.check) 20212 4 = true := by decide +kernel
private theorem five20216 : run (FastGram.check) 20216 4 = true := by decide +kernel
private theorem five20220 : run (FastGram.check) 20220 4 = true := by decide +kernel
private theorem five20224 : run (FastGram.check) 20224 4 = true := by decide +kernel
private theorem five20228 : run (FastGram.check) 20228 4 = true := by decide +kernel
private theorem five20232 : run (FastGram.check) 20232 4 = true := by decide +kernel
private theorem five20236 : run (FastGram.check) 20236 4 = true := by decide +kernel
private theorem five20240 : run (FastGram.check) 20240 4 = true := by decide +kernel
private theorem five20244 : run (FastGram.check) 20244 4 = true := by decide +kernel
private theorem five20248 : run (FastGram.check) 20248 4 = true := by decide +kernel
private theorem five20252 : run (FastGram.check) 20252 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 20160 20256 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five20160) (join (sound five20164) (sound five20168))) (join (sound five20172) (join (sound five20176) (sound five20180)))) (join (join (sound five20184) (join (sound five20188) (sound five20192))) (join (sound five20196) (join (sound five20200) (sound five20204))))) (join (join (join (sound five20208) (join (sound five20212) (sound five20216))) (join (sound five20220) (join (sound five20224) (sound five20228)))) (join (join (sound five20232) (join (sound five20236) (sound five20240))) (join (sound five20244) (join (sound five20248) (sound five20252)))))) : Span (FastGram.check) 20160 20256) i lo hi
end TuranK4Minus.ShapeChecks7.B210
