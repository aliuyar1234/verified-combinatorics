import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B200
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five19200 : run (FastGram.check) 19200 4 = true := by decide +kernel
private theorem five19204 : run (FastGram.check) 19204 4 = true := by decide +kernel
private theorem five19208 : run (FastGram.check) 19208 4 = true := by decide +kernel
private theorem five19212 : run (FastGram.check) 19212 4 = true := by decide +kernel
private theorem five19216 : run (FastGram.check) 19216 4 = true := by decide +kernel
private theorem five19220 : run (FastGram.check) 19220 4 = true := by decide +kernel
private theorem five19224 : run (FastGram.check) 19224 4 = true := by decide +kernel
private theorem five19228 : run (FastGram.check) 19228 4 = true := by decide +kernel
private theorem five19232 : run (FastGram.check) 19232 4 = true := by decide +kernel
private theorem five19236 : run (FastGram.check) 19236 4 = true := by decide +kernel
private theorem five19240 : run (FastGram.check) 19240 4 = true := by decide +kernel
private theorem five19244 : run (FastGram.check) 19244 4 = true := by decide +kernel
private theorem five19248 : run (FastGram.check) 19248 4 = true := by decide +kernel
private theorem five19252 : run (FastGram.check) 19252 4 = true := by decide +kernel
private theorem five19256 : run (FastGram.check) 19256 4 = true := by decide +kernel
private theorem five19260 : run (FastGram.check) 19260 4 = true := by decide +kernel
private theorem five19264 : run (FastGram.check) 19264 4 = true := by decide +kernel
private theorem five19268 : run (FastGram.check) 19268 4 = true := by decide +kernel
private theorem five19272 : run (FastGram.check) 19272 4 = true := by decide +kernel
private theorem five19276 : run (FastGram.check) 19276 4 = true := by decide +kernel
private theorem five19280 : run (FastGram.check) 19280 4 = true := by decide +kernel
private theorem five19284 : run (FastGram.check) 19284 4 = true := by decide +kernel
private theorem five19288 : run (FastGram.check) 19288 4 = true := by decide +kernel
private theorem five19292 : run (FastGram.check) 19292 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 19200 19296 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five19200) (join (sound five19204) (sound five19208))) (join (sound five19212) (join (sound five19216) (sound five19220)))) (join (join (sound five19224) (join (sound five19228) (sound five19232))) (join (sound five19236) (join (sound five19240) (sound five19244))))) (join (join (join (sound five19248) (join (sound five19252) (sound five19256))) (join (sound five19260) (join (sound five19264) (sound five19268)))) (join (join (sound five19272) (join (sound five19276) (sound five19280))) (join (sound five19284) (join (sound five19288) (sound five19292)))))) : Span (FastGram.check) 19200 19296) i lo hi
end TuranK4Minus.ShapeChecks7.B200
