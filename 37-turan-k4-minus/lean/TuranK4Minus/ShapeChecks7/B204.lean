import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B204
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five19584 : run (FastGram.check) 19584 4 = true := by decide +kernel
private theorem five19588 : run (FastGram.check) 19588 4 = true := by decide +kernel
private theorem five19592 : run (FastGram.check) 19592 4 = true := by decide +kernel
private theorem five19596 : run (FastGram.check) 19596 4 = true := by decide +kernel
private theorem five19600 : run (FastGram.check) 19600 4 = true := by decide +kernel
private theorem five19604 : run (FastGram.check) 19604 4 = true := by decide +kernel
private theorem five19608 : run (FastGram.check) 19608 4 = true := by decide +kernel
private theorem five19612 : run (FastGram.check) 19612 4 = true := by decide +kernel
private theorem five19616 : run (FastGram.check) 19616 4 = true := by decide +kernel
private theorem five19620 : run (FastGram.check) 19620 4 = true := by decide +kernel
private theorem five19624 : run (FastGram.check) 19624 4 = true := by decide +kernel
private theorem five19628 : run (FastGram.check) 19628 4 = true := by decide +kernel
private theorem five19632 : run (FastGram.check) 19632 4 = true := by decide +kernel
private theorem five19636 : run (FastGram.check) 19636 4 = true := by decide +kernel
private theorem five19640 : run (FastGram.check) 19640 4 = true := by decide +kernel
private theorem five19644 : run (FastGram.check) 19644 4 = true := by decide +kernel
private theorem five19648 : run (FastGram.check) 19648 4 = true := by decide +kernel
private theorem five19652 : run (FastGram.check) 19652 4 = true := by decide +kernel
private theorem five19656 : run (FastGram.check) 19656 4 = true := by decide +kernel
private theorem five19660 : run (FastGram.check) 19660 4 = true := by decide +kernel
private theorem five19664 : run (FastGram.check) 19664 4 = true := by decide +kernel
private theorem five19668 : run (FastGram.check) 19668 4 = true := by decide +kernel
private theorem five19672 : run (FastGram.check) 19672 4 = true := by decide +kernel
private theorem five19676 : run (FastGram.check) 19676 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 19584 19680 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five19584) (join (sound five19588) (sound five19592))) (join (sound five19596) (join (sound five19600) (sound five19604)))) (join (join (sound five19608) (join (sound five19612) (sound five19616))) (join (sound five19620) (join (sound five19624) (sound five19628))))) (join (join (join (sound five19632) (join (sound five19636) (sound five19640))) (join (sound five19644) (join (sound five19648) (sound five19652)))) (join (join (sound five19656) (join (sound five19660) (sound five19664))) (join (sound five19668) (join (sound five19672) (sound five19676)))))) : Span (FastGram.check) 19584 19680) i lo hi
end TuranK4Minus.ShapeChecks7.B204
