import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B152
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five14592 : run (FastGram.check) 14592 4 = true := by decide +kernel
private theorem five14596 : run (FastGram.check) 14596 4 = true := by decide +kernel
private theorem five14600 : run (FastGram.check) 14600 4 = true := by decide +kernel
private theorem five14604 : run (FastGram.check) 14604 4 = true := by decide +kernel
private theorem five14608 : run (FastGram.check) 14608 4 = true := by decide +kernel
private theorem five14612 : run (FastGram.check) 14612 4 = true := by decide +kernel
private theorem five14616 : run (FastGram.check) 14616 4 = true := by decide +kernel
private theorem five14620 : run (FastGram.check) 14620 4 = true := by decide +kernel
private theorem five14624 : run (FastGram.check) 14624 4 = true := by decide +kernel
private theorem five14628 : run (FastGram.check) 14628 4 = true := by decide +kernel
private theorem five14632 : run (FastGram.check) 14632 4 = true := by decide +kernel
private theorem five14636 : run (FastGram.check) 14636 4 = true := by decide +kernel
private theorem five14640 : run (FastGram.check) 14640 4 = true := by decide +kernel
private theorem five14644 : run (FastGram.check) 14644 4 = true := by decide +kernel
private theorem five14648 : run (FastGram.check) 14648 4 = true := by decide +kernel
private theorem five14652 : run (FastGram.check) 14652 4 = true := by decide +kernel
private theorem five14656 : run (FastGram.check) 14656 4 = true := by decide +kernel
private theorem five14660 : run (FastGram.check) 14660 4 = true := by decide +kernel
private theorem five14664 : run (FastGram.check) 14664 4 = true := by decide +kernel
private theorem five14668 : run (FastGram.check) 14668 4 = true := by decide +kernel
private theorem five14672 : run (FastGram.check) 14672 4 = true := by decide +kernel
private theorem five14676 : run (FastGram.check) 14676 4 = true := by decide +kernel
private theorem five14680 : run (FastGram.check) 14680 4 = true := by decide +kernel
private theorem five14684 : run (FastGram.check) 14684 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 14592 14688 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five14592) (join (sound five14596) (sound five14600))) (join (sound five14604) (join (sound five14608) (sound five14612)))) (join (join (sound five14616) (join (sound five14620) (sound five14624))) (join (sound five14628) (join (sound five14632) (sound five14636))))) (join (join (join (sound five14640) (join (sound five14644) (sound five14648))) (join (sound five14652) (join (sound five14656) (sound five14660)))) (join (join (sound five14664) (join (sound five14668) (sound five14672))) (join (sound five14676) (join (sound five14680) (sound five14684)))))) : Span (FastGram.check) 14592 14688) i lo hi
end TuranK4Minus.ShapeChecks7.B152
