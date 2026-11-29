import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B79
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five7584 : run (FastFive.check .five) 7584 4 = true := by decide +kernel
private theorem five7588 : run (FastFive.check .five) 7588 4 = true := by decide +kernel
private theorem five7592 : run (FastFive.check .five) 7592 4 = true := by decide +kernel
private theorem five7596 : run (FastFive.check .five) 7596 4 = true := by decide +kernel
private theorem five7600 : run (FastFive.check .five) 7600 4 = true := by decide +kernel
private theorem five7604 : run (FastFive.check .five) 7604 4 = true := by decide +kernel
private theorem five7608 : run (FastFive.check .five) 7608 4 = true := by decide +kernel
private theorem five7612 : run (FastFive.check .five) 7612 4 = true := by decide +kernel
private theorem five7616 : run (FastFive.check .five) 7616 4 = true := by decide +kernel
private theorem five7620 : run (FastFive.check .five) 7620 4 = true := by decide +kernel
private theorem five7624 : run (FastFive.check .five) 7624 4 = true := by decide +kernel
private theorem five7628 : run (FastFive.check .five) 7628 4 = true := by decide +kernel
private theorem five7632 : run (FastFive.check .five) 7632 4 = true := by decide +kernel
private theorem five7636 : run (FastFive.check .five) 7636 4 = true := by decide +kernel
private theorem five7640 : run (FastFive.check .five) 7640 4 = true := by decide +kernel
private theorem five7644 : run (FastFive.check .five) 7644 4 = true := by decide +kernel
private theorem five7648 : run (FastFive.check .five) 7648 4 = true := by decide +kernel
private theorem five7652 : run (FastFive.check .five) 7652 4 = true := by decide +kernel
private theorem five7656 : run (FastFive.check .five) 7656 4 = true := by decide +kernel
private theorem five7660 : run (FastFive.check .five) 7660 4 = true := by decide +kernel
private theorem five7664 : run (FastFive.check .five) 7664 4 = true := by decide +kernel
private theorem five7668 : run (FastFive.check .five) 7668 4 = true := by decide +kernel
private theorem five7672 : run (FastFive.check .five) 7672 4 = true := by decide +kernel
private theorem five7676 : run (FastFive.check .five) 7676 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 7584 7680 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five7584) (join (sound five7588) (sound five7592))) (join (sound five7596) (join (sound five7600) (sound five7604)))) (join (join (sound five7608) (join (sound five7612) (sound five7616))) (join (sound five7620) (join (sound five7624) (sound five7628))))) (join (join (join (sound five7632) (join (sound five7636) (sound five7640))) (join (sound five7644) (join (sound five7648) (sound five7652)))) (join (join (sound five7656) (join (sound five7660) (sound five7664))) (join (sound five7668) (join (sound five7672) (sound five7676)))))) : Span (FastFive.check .five) 7584 7680) i lo hi
end TuranK4Minus.ShapeChecks7.B79
