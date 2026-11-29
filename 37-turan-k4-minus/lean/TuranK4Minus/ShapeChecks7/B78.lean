import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B78
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five7488 : run (FastFive.check .five) 7488 4 = true := by decide +kernel
private theorem five7492 : run (FastFive.check .five) 7492 4 = true := by decide +kernel
private theorem five7496 : run (FastFive.check .five) 7496 4 = true := by decide +kernel
private theorem five7500 : run (FastFive.check .five) 7500 4 = true := by decide +kernel
private theorem five7504 : run (FastFive.check .five) 7504 4 = true := by decide +kernel
private theorem five7508 : run (FastFive.check .five) 7508 4 = true := by decide +kernel
private theorem five7512 : run (FastFive.check .five) 7512 4 = true := by decide +kernel
private theorem five7516 : run (FastFive.check .five) 7516 4 = true := by decide +kernel
private theorem five7520 : run (FastFive.check .five) 7520 4 = true := by decide +kernel
private theorem five7524 : run (FastFive.check .five) 7524 4 = true := by decide +kernel
private theorem five7528 : run (FastFive.check .five) 7528 4 = true := by decide +kernel
private theorem five7532 : run (FastFive.check .five) 7532 4 = true := by decide +kernel
private theorem five7536 : run (FastFive.check .five) 7536 4 = true := by decide +kernel
private theorem five7540 : run (FastFive.check .five) 7540 4 = true := by decide +kernel
private theorem five7544 : run (FastFive.check .five) 7544 4 = true := by decide +kernel
private theorem five7548 : run (FastFive.check .five) 7548 4 = true := by decide +kernel
private theorem five7552 : run (FastFive.check .five) 7552 4 = true := by decide +kernel
private theorem five7556 : run (FastFive.check .five) 7556 4 = true := by decide +kernel
private theorem five7560 : run (FastFive.check .five) 7560 4 = true := by decide +kernel
private theorem five7564 : run (FastFive.check .five) 7564 4 = true := by decide +kernel
private theorem five7568 : run (FastFive.check .five) 7568 4 = true := by decide +kernel
private theorem five7572 : run (FastFive.check .five) 7572 4 = true := by decide +kernel
private theorem five7576 : run (FastFive.check .five) 7576 4 = true := by decide +kernel
private theorem five7580 : run (FastFive.check .five) 7580 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 7488 7584 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five7488) (join (sound five7492) (sound five7496))) (join (sound five7500) (join (sound five7504) (sound five7508)))) (join (join (sound five7512) (join (sound five7516) (sound five7520))) (join (sound five7524) (join (sound five7528) (sound five7532))))) (join (join (join (sound five7536) (join (sound five7540) (sound five7544))) (join (sound five7548) (join (sound five7552) (sound five7556)))) (join (join (sound five7560) (join (sound five7564) (sound five7568))) (join (sound five7572) (join (sound five7576) (sound five7580)))))) : Span (FastFive.check .five) 7488 7584) i lo hi
end TuranK4Minus.ShapeChecks7.B78
