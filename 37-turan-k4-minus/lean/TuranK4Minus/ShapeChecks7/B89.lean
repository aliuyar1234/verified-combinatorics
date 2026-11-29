import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B89
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five8544 : run (FastFive.check .five) 8544 4 = true := by decide +kernel
private theorem five8548 : run (FastFive.check .five) 8548 4 = true := by decide +kernel
private theorem five8552 : run (FastFive.check .five) 8552 4 = true := by decide +kernel
private theorem five8556 : run (FastFive.check .five) 8556 4 = true := by decide +kernel
private theorem five8560 : run (FastFive.check .five) 8560 4 = true := by decide +kernel
private theorem five8564 : run (FastFive.check .five) 8564 4 = true := by decide +kernel
private theorem five8568 : run (FastFive.check .five) 8568 4 = true := by decide +kernel
private theorem five8572 : run (FastFive.check .five) 8572 4 = true := by decide +kernel
private theorem five8576 : run (FastFive.check .five) 8576 4 = true := by decide +kernel
private theorem five8580 : run (FastFive.check .five) 8580 4 = true := by decide +kernel
private theorem five8584 : run (FastFive.check .five) 8584 4 = true := by decide +kernel
private theorem five8588 : run (FastFive.check .five) 8588 4 = true := by decide +kernel
private theorem five8592 : run (FastFive.check .five) 8592 4 = true := by decide +kernel
private theorem five8596 : run (FastFive.check .five) 8596 4 = true := by decide +kernel
private theorem five8600 : run (FastFive.check .five) 8600 4 = true := by decide +kernel
private theorem five8604 : run (FastFive.check .five) 8604 4 = true := by decide +kernel
private theorem five8608 : run (FastFive.check .five) 8608 4 = true := by decide +kernel
private theorem five8612 : run (FastFive.check .five) 8612 4 = true := by decide +kernel
private theorem five8616 : run (FastFive.check .five) 8616 4 = true := by decide +kernel
private theorem five8620 : run (FastFive.check .five) 8620 4 = true := by decide +kernel
private theorem five8624 : run (FastFive.check .five) 8624 4 = true := by decide +kernel
private theorem five8628 : run (FastFive.check .five) 8628 4 = true := by decide +kernel
private theorem five8632 : run (FastFive.check .five) 8632 4 = true := by decide +kernel
private theorem five8636 : run (FastFive.check .five) 8636 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 8544 8640 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five8544) (join (sound five8548) (sound five8552))) (join (sound five8556) (join (sound five8560) (sound five8564)))) (join (join (sound five8568) (join (sound five8572) (sound five8576))) (join (sound five8580) (join (sound five8584) (sound five8588))))) (join (join (join (sound five8592) (join (sound five8596) (sound five8600))) (join (sound five8604) (join (sound five8608) (sound five8612)))) (join (join (sound five8616) (join (sound five8620) (sound five8624))) (join (sound five8628) (join (sound five8632) (sound five8636)))))) : Span (FastFive.check .five) 8544 8640) i lo hi
end TuranK4Minus.ShapeChecks7.B89
