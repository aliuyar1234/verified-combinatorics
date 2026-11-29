import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B235
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five22560 : run (FastGram.check) 22560 4 = true := by decide +kernel
private theorem five22564 : run (FastGram.check) 22564 4 = true := by decide +kernel
private theorem five22568 : run (FastGram.check) 22568 4 = true := by decide +kernel
private theorem five22572 : run (FastGram.check) 22572 4 = true := by decide +kernel
private theorem five22576 : run (FastGram.check) 22576 4 = true := by decide +kernel
private theorem five22580 : run (FastGram.check) 22580 4 = true := by decide +kernel
private theorem five22584 : run (FastGram.check) 22584 4 = true := by decide +kernel
private theorem five22588 : run (FastGram.check) 22588 4 = true := by decide +kernel
private theorem five22592 : run (FastGram.check) 22592 4 = true := by decide +kernel
private theorem five22596 : run (FastGram.check) 22596 4 = true := by decide +kernel
private theorem five22600 : run (FastGram.check) 22600 4 = true := by decide +kernel
private theorem five22604 : run (FastGram.check) 22604 4 = true := by decide +kernel
private theorem five22608 : run (FastGram.check) 22608 4 = true := by decide +kernel
private theorem five22612 : run (FastGram.check) 22612 4 = true := by decide +kernel
private theorem five22616 : run (FastGram.check) 22616 4 = true := by decide +kernel
private theorem five22620 : run (FastGram.check) 22620 4 = true := by decide +kernel
private theorem five22624 : run (FastGram.check) 22624 4 = true := by decide +kernel
private theorem five22628 : run (FastGram.check) 22628 4 = true := by decide +kernel
private theorem five22632 : run (FastGram.check) 22632 4 = true := by decide +kernel
private theorem five22636 : run (FastGram.check) 22636 4 = true := by decide +kernel
private theorem five22640 : run (FastGram.check) 22640 4 = true := by decide +kernel
private theorem five22644 : run (FastGram.check) 22644 4 = true := by decide +kernel
private theorem five22648 : run (FastGram.check) 22648 4 = true := by decide +kernel
private theorem five22652 : run (FastGram.check) 22652 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 22560 22656 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five22560) (join (sound five22564) (sound five22568))) (join (sound five22572) (join (sound five22576) (sound five22580)))) (join (join (sound five22584) (join (sound five22588) (sound five22592))) (join (sound five22596) (join (sound five22600) (sound five22604))))) (join (join (join (sound five22608) (join (sound five22612) (sound five22616))) (join (sound five22620) (join (sound five22624) (sound five22628)))) (join (join (sound five22632) (join (sound five22636) (sound five22640))) (join (sound five22644) (join (sound five22648) (sound five22652)))))) : Span (FastGram.check) 22560 22656) i lo hi
end TuranK4Minus.ShapeChecks7.B235
