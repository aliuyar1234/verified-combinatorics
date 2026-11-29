import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B173
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five16608 : run (FastGram.check) 16608 4 = true := by decide +kernel
private theorem five16612 : run (FastGram.check) 16612 4 = true := by decide +kernel
private theorem five16616 : run (FastGram.check) 16616 4 = true := by decide +kernel
private theorem five16620 : run (FastGram.check) 16620 4 = true := by decide +kernel
private theorem five16624 : run (FastGram.check) 16624 4 = true := by decide +kernel
private theorem five16628 : run (FastGram.check) 16628 4 = true := by decide +kernel
private theorem five16632 : run (FastGram.check) 16632 4 = true := by decide +kernel
private theorem five16636 : run (FastGram.check) 16636 4 = true := by decide +kernel
private theorem five16640 : run (FastGram.check) 16640 4 = true := by decide +kernel
private theorem five16644 : run (FastGram.check) 16644 4 = true := by decide +kernel
private theorem five16648 : run (FastGram.check) 16648 4 = true := by decide +kernel
private theorem five16652 : run (FastGram.check) 16652 4 = true := by decide +kernel
private theorem five16656 : run (FastGram.check) 16656 4 = true := by decide +kernel
private theorem five16660 : run (FastGram.check) 16660 4 = true := by decide +kernel
private theorem five16664 : run (FastGram.check) 16664 4 = true := by decide +kernel
private theorem five16668 : run (FastGram.check) 16668 4 = true := by decide +kernel
private theorem five16672 : run (FastGram.check) 16672 4 = true := by decide +kernel
private theorem five16676 : run (FastGram.check) 16676 4 = true := by decide +kernel
private theorem five16680 : run (FastGram.check) 16680 4 = true := by decide +kernel
private theorem five16684 : run (FastGram.check) 16684 4 = true := by decide +kernel
private theorem five16688 : run (FastGram.check) 16688 4 = true := by decide +kernel
private theorem five16692 : run (FastGram.check) 16692 4 = true := by decide +kernel
private theorem five16696 : run (FastGram.check) 16696 4 = true := by decide +kernel
private theorem five16700 : run (FastGram.check) 16700 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 16608 16704 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five16608) (join (sound five16612) (sound five16616))) (join (sound five16620) (join (sound five16624) (sound five16628)))) (join (join (sound five16632) (join (sound five16636) (sound five16640))) (join (sound five16644) (join (sound five16648) (sound five16652))))) (join (join (join (sound five16656) (join (sound five16660) (sound five16664))) (join (sound five16668) (join (sound five16672) (sound five16676)))) (join (join (sound five16680) (join (sound five16684) (sound five16688))) (join (sound five16692) (join (sound five16696) (sound five16700)))))) : Span (FastGram.check) 16608 16704) i lo hi
end TuranK4Minus.ShapeChecks7.B173
