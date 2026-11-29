import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B54
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five5184 : run (FastFive.check .five) 5184 4 = true := by decide +kernel
private theorem five5188 : run (FastFive.check .five) 5188 4 = true := by decide +kernel
private theorem five5192 : run (FastFive.check .five) 5192 4 = true := by decide +kernel
private theorem five5196 : run (FastFive.check .five) 5196 4 = true := by decide +kernel
private theorem five5200 : run (FastFive.check .five) 5200 4 = true := by decide +kernel
private theorem five5204 : run (FastFive.check .five) 5204 4 = true := by decide +kernel
private theorem five5208 : run (FastFive.check .five) 5208 4 = true := by decide +kernel
private theorem five5212 : run (FastFive.check .five) 5212 4 = true := by decide +kernel
private theorem five5216 : run (FastFive.check .five) 5216 4 = true := by decide +kernel
private theorem five5220 : run (FastFive.check .five) 5220 4 = true := by decide +kernel
private theorem five5224 : run (FastFive.check .five) 5224 4 = true := by decide +kernel
private theorem five5228 : run (FastFive.check .five) 5228 4 = true := by decide +kernel
private theorem five5232 : run (FastFive.check .five) 5232 4 = true := by decide +kernel
private theorem five5236 : run (FastFive.check .five) 5236 4 = true := by decide +kernel
private theorem five5240 : run (FastFive.check .five) 5240 4 = true := by decide +kernel
private theorem five5244 : run (FastFive.check .five) 5244 4 = true := by decide +kernel
private theorem five5248 : run (FastFive.check .five) 5248 4 = true := by decide +kernel
private theorem five5252 : run (FastFive.check .five) 5252 4 = true := by decide +kernel
private theorem five5256 : run (FastFive.check .five) 5256 4 = true := by decide +kernel
private theorem five5260 : run (FastFive.check .five) 5260 4 = true := by decide +kernel
private theorem five5264 : run (FastFive.check .five) 5264 4 = true := by decide +kernel
private theorem five5268 : run (FastFive.check .five) 5268 4 = true := by decide +kernel
private theorem five5272 : run (FastFive.check .five) 5272 4 = true := by decide +kernel
private theorem five5276 : run (FastFive.check .five) 5276 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 5184 5280 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five5184) (join (sound five5188) (sound five5192))) (join (sound five5196) (join (sound five5200) (sound five5204)))) (join (join (sound five5208) (join (sound five5212) (sound five5216))) (join (sound five5220) (join (sound five5224) (sound five5228))))) (join (join (join (sound five5232) (join (sound five5236) (sound five5240))) (join (sound five5244) (join (sound five5248) (sound five5252)))) (join (join (sound five5256) (join (sound five5260) (sound five5264))) (join (sound five5268) (join (sound five5272) (sound five5276)))))) : Span (FastFive.check .five) 5184 5280) i lo hi
end TuranK4Minus.ShapeChecks7.B54
