import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B110
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five10560 : run (FastGram.check) 10560 4 = true := by decide +kernel
private theorem five10564 : run (FastGram.check) 10564 4 = true := by decide +kernel
private theorem five10568 : run (FastGram.check) 10568 4 = true := by decide +kernel
private theorem five10572 : run (FastGram.check) 10572 4 = true := by decide +kernel
private theorem five10576 : run (FastGram.check) 10576 4 = true := by decide +kernel
private theorem five10580 : run (FastGram.check) 10580 4 = true := by decide +kernel
private theorem five10584 : run (FastGram.check) 10584 4 = true := by decide +kernel
private theorem five10588 : run (FastGram.check) 10588 4 = true := by decide +kernel
private theorem five10592 : run (FastGram.check) 10592 4 = true := by decide +kernel
private theorem five10596 : run (FastGram.check) 10596 4 = true := by decide +kernel
private theorem five10600 : run (FastGram.check) 10600 4 = true := by decide +kernel
private theorem five10604 : run (FastGram.check) 10604 4 = true := by decide +kernel
private theorem five10608 : run (FastGram.check) 10608 4 = true := by decide +kernel
private theorem five10612 : run (FastGram.check) 10612 4 = true := by decide +kernel
private theorem five10616 : run (FastGram.check) 10616 4 = true := by decide +kernel
private theorem five10620 : run (FastGram.check) 10620 4 = true := by decide +kernel
private theorem five10624 : run (FastGram.check) 10624 4 = true := by decide +kernel
private theorem five10628 : run (FastGram.check) 10628 4 = true := by decide +kernel
private theorem five10632 : run (FastGram.check) 10632 4 = true := by decide +kernel
private theorem five10636 : run (FastGram.check) 10636 4 = true := by decide +kernel
private theorem five10640 : run (FastGram.check) 10640 4 = true := by decide +kernel
private theorem five10644 : run (FastGram.check) 10644 4 = true := by decide +kernel
private theorem five10648 : run (FastGram.check) 10648 4 = true := by decide +kernel
private theorem five10652 : run (FastGram.check) 10652 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 10560 10656 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five10560) (join (sound five10564) (sound five10568))) (join (sound five10572) (join (sound five10576) (sound five10580)))) (join (join (sound five10584) (join (sound five10588) (sound five10592))) (join (sound five10596) (join (sound five10600) (sound five10604))))) (join (join (join (sound five10608) (join (sound five10612) (sound five10616))) (join (sound five10620) (join (sound five10624) (sound five10628)))) (join (join (sound five10632) (join (sound five10636) (sound five10640))) (join (sound five10644) (join (sound five10648) (sound five10652)))))) : Span (FastGram.check) 10560 10656) i lo hi
end TuranK4Minus.ShapeChecks7.B110
