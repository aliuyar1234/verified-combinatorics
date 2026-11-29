import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B179
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five17184 : run (FastGram.check) 17184 4 = true := by decide +kernel
private theorem five17188 : run (FastGram.check) 17188 4 = true := by decide +kernel
private theorem five17192 : run (FastGram.check) 17192 4 = true := by decide +kernel
private theorem five17196 : run (FastGram.check) 17196 4 = true := by decide +kernel
private theorem five17200 : run (FastGram.check) 17200 4 = true := by decide +kernel
private theorem five17204 : run (FastGram.check) 17204 4 = true := by decide +kernel
private theorem five17208 : run (FastGram.check) 17208 4 = true := by decide +kernel
private theorem five17212 : run (FastGram.check) 17212 4 = true := by decide +kernel
private theorem five17216 : run (FastGram.check) 17216 4 = true := by decide +kernel
private theorem five17220 : run (FastGram.check) 17220 4 = true := by decide +kernel
private theorem five17224 : run (FastGram.check) 17224 4 = true := by decide +kernel
private theorem five17228 : run (FastGram.check) 17228 4 = true := by decide +kernel
private theorem five17232 : run (FastGram.check) 17232 4 = true := by decide +kernel
private theorem five17236 : run (FastGram.check) 17236 4 = true := by decide +kernel
private theorem five17240 : run (FastGram.check) 17240 4 = true := by decide +kernel
private theorem five17244 : run (FastGram.check) 17244 4 = true := by decide +kernel
private theorem five17248 : run (FastGram.check) 17248 4 = true := by decide +kernel
private theorem five17252 : run (FastGram.check) 17252 4 = true := by decide +kernel
private theorem five17256 : run (FastGram.check) 17256 4 = true := by decide +kernel
private theorem five17260 : run (FastGram.check) 17260 4 = true := by decide +kernel
private theorem five17264 : run (FastGram.check) 17264 4 = true := by decide +kernel
private theorem five17268 : run (FastGram.check) 17268 4 = true := by decide +kernel
private theorem five17272 : run (FastGram.check) 17272 4 = true := by decide +kernel
private theorem five17276 : run (FastGram.check) 17276 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 17184 17280 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five17184) (join (sound five17188) (sound five17192))) (join (sound five17196) (join (sound five17200) (sound five17204)))) (join (join (sound five17208) (join (sound five17212) (sound five17216))) (join (sound five17220) (join (sound five17224) (sound five17228))))) (join (join (join (sound five17232) (join (sound five17236) (sound five17240))) (join (sound five17244) (join (sound five17248) (sound five17252)))) (join (join (sound five17256) (join (sound five17260) (sound five17264))) (join (sound five17268) (join (sound five17272) (sound five17276)))))) : Span (FastGram.check) 17184 17280) i lo hi
end TuranK4Minus.ShapeChecks7.B179
