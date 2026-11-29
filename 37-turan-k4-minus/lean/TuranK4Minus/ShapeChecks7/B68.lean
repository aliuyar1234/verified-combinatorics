import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B68
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five6528 : run (FastFive.check .five) 6528 4 = true := by decide +kernel
private theorem five6532 : run (FastFive.check .five) 6532 4 = true := by decide +kernel
private theorem five6536 : run (FastFive.check .five) 6536 4 = true := by decide +kernel
private theorem five6540 : run (FastFive.check .five) 6540 4 = true := by decide +kernel
private theorem five6544 : run (FastFive.check .five) 6544 4 = true := by decide +kernel
private theorem five6548 : run (FastFive.check .five) 6548 4 = true := by decide +kernel
private theorem five6552 : run (FastFive.check .five) 6552 4 = true := by decide +kernel
private theorem five6556 : run (FastFive.check .five) 6556 4 = true := by decide +kernel
private theorem five6560 : run (FastFive.check .five) 6560 4 = true := by decide +kernel
private theorem five6564 : run (FastFive.check .five) 6564 4 = true := by decide +kernel
private theorem five6568 : run (FastFive.check .five) 6568 4 = true := by decide +kernel
private theorem five6572 : run (FastFive.check .five) 6572 4 = true := by decide +kernel
private theorem five6576 : run (FastFive.check .five) 6576 4 = true := by decide +kernel
private theorem five6580 : run (FastFive.check .five) 6580 4 = true := by decide +kernel
private theorem five6584 : run (FastFive.check .five) 6584 4 = true := by decide +kernel
private theorem five6588 : run (FastFive.check .five) 6588 4 = true := by decide +kernel
private theorem five6592 : run (FastFive.check .five) 6592 4 = true := by decide +kernel
private theorem five6596 : run (FastFive.check .five) 6596 4 = true := by decide +kernel
private theorem five6600 : run (FastFive.check .five) 6600 4 = true := by decide +kernel
private theorem five6604 : run (FastFive.check .five) 6604 4 = true := by decide +kernel
private theorem five6608 : run (FastFive.check .five) 6608 4 = true := by decide +kernel
private theorem five6612 : run (FastFive.check .five) 6612 4 = true := by decide +kernel
private theorem five6616 : run (FastFive.check .five) 6616 4 = true := by decide +kernel
private theorem five6620 : run (FastFive.check .five) 6620 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 6528 6624 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five6528) (join (sound five6532) (sound five6536))) (join (sound five6540) (join (sound five6544) (sound five6548)))) (join (join (sound five6552) (join (sound five6556) (sound five6560))) (join (sound five6564) (join (sound five6568) (sound five6572))))) (join (join (join (sound five6576) (join (sound five6580) (sound five6584))) (join (sound five6588) (join (sound five6592) (sound five6596)))) (join (join (sound five6600) (join (sound five6604) (sound five6608))) (join (sound five6612) (join (sound five6616) (sound five6620)))))) : Span (FastFive.check .five) 6528 6624) i lo hi
end TuranK4Minus.ShapeChecks7.B68
