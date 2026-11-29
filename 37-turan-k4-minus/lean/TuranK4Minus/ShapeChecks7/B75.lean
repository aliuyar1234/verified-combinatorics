import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B75
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five7200 : run (FastFive.check .five) 7200 4 = true := by decide +kernel
private theorem five7204 : run (FastFive.check .five) 7204 4 = true := by decide +kernel
private theorem five7208 : run (FastFive.check .five) 7208 4 = true := by decide +kernel
private theorem five7212 : run (FastFive.check .five) 7212 4 = true := by decide +kernel
private theorem five7216 : run (FastFive.check .five) 7216 4 = true := by decide +kernel
private theorem five7220 : run (FastFive.check .five) 7220 4 = true := by decide +kernel
private theorem five7224 : run (FastFive.check .five) 7224 4 = true := by decide +kernel
private theorem five7228 : run (FastFive.check .five) 7228 4 = true := by decide +kernel
private theorem five7232 : run (FastFive.check .five) 7232 4 = true := by decide +kernel
private theorem five7236 : run (FastFive.check .five) 7236 4 = true := by decide +kernel
private theorem five7240 : run (FastFive.check .five) 7240 4 = true := by decide +kernel
private theorem five7244 : run (FastFive.check .five) 7244 4 = true := by decide +kernel
private theorem five7248 : run (FastFive.check .five) 7248 4 = true := by decide +kernel
private theorem five7252 : run (FastFive.check .five) 7252 4 = true := by decide +kernel
private theorem five7256 : run (FastFive.check .five) 7256 4 = true := by decide +kernel
private theorem five7260 : run (FastFive.check .five) 7260 4 = true := by decide +kernel
private theorem five7264 : run (FastFive.check .five) 7264 4 = true := by decide +kernel
private theorem five7268 : run (FastFive.check .five) 7268 4 = true := by decide +kernel
private theorem five7272 : run (FastFive.check .five) 7272 4 = true := by decide +kernel
private theorem five7276 : run (FastFive.check .five) 7276 4 = true := by decide +kernel
private theorem five7280 : run (FastFive.check .five) 7280 4 = true := by decide +kernel
private theorem five7284 : run (FastFive.check .five) 7284 4 = true := by decide +kernel
private theorem five7288 : run (FastFive.check .five) 7288 4 = true := by decide +kernel
private theorem five7292 : run (FastFive.check .five) 7292 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 7200 7296 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five7200) (join (sound five7204) (sound five7208))) (join (sound five7212) (join (sound five7216) (sound five7220)))) (join (join (sound five7224) (join (sound five7228) (sound five7232))) (join (sound five7236) (join (sound five7240) (sound five7244))))) (join (join (join (sound five7248) (join (sound five7252) (sound five7256))) (join (sound five7260) (join (sound five7264) (sound five7268)))) (join (join (sound five7272) (join (sound five7276) (sound five7280))) (join (sound five7284) (join (sound five7288) (sound five7292)))))) : Span (FastFive.check .five) 7200 7296) i lo hi
end TuranK4Minus.ShapeChecks7.B75
