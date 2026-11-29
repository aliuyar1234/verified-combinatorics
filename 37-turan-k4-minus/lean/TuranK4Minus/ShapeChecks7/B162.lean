import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B162
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five15552 : run (FastGram.check) 15552 4 = true := by decide +kernel
private theorem five15556 : run (FastGram.check) 15556 4 = true := by decide +kernel
private theorem five15560 : run (FastGram.check) 15560 4 = true := by decide +kernel
private theorem five15564 : run (FastGram.check) 15564 4 = true := by decide +kernel
private theorem five15568 : run (FastGram.check) 15568 4 = true := by decide +kernel
private theorem five15572 : run (FastGram.check) 15572 4 = true := by decide +kernel
private theorem five15576 : run (FastGram.check) 15576 4 = true := by decide +kernel
private theorem five15580 : run (FastGram.check) 15580 4 = true := by decide +kernel
private theorem five15584 : run (FastGram.check) 15584 4 = true := by decide +kernel
private theorem five15588 : run (FastGram.check) 15588 4 = true := by decide +kernel
private theorem five15592 : run (FastGram.check) 15592 4 = true := by decide +kernel
private theorem five15596 : run (FastGram.check) 15596 4 = true := by decide +kernel
private theorem five15600 : run (FastGram.check) 15600 4 = true := by decide +kernel
private theorem five15604 : run (FastGram.check) 15604 4 = true := by decide +kernel
private theorem five15608 : run (FastGram.check) 15608 4 = true := by decide +kernel
private theorem five15612 : run (FastGram.check) 15612 4 = true := by decide +kernel
private theorem five15616 : run (FastGram.check) 15616 4 = true := by decide +kernel
private theorem five15620 : run (FastGram.check) 15620 4 = true := by decide +kernel
private theorem five15624 : run (FastGram.check) 15624 4 = true := by decide +kernel
private theorem five15628 : run (FastGram.check) 15628 4 = true := by decide +kernel
private theorem five15632 : run (FastGram.check) 15632 4 = true := by decide +kernel
private theorem five15636 : run (FastGram.check) 15636 4 = true := by decide +kernel
private theorem five15640 : run (FastGram.check) 15640 4 = true := by decide +kernel
private theorem five15644 : run (FastGram.check) 15644 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 15552 15648 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five15552) (join (sound five15556) (sound five15560))) (join (sound five15564) (join (sound five15568) (sound five15572)))) (join (join (sound five15576) (join (sound five15580) (sound five15584))) (join (sound five15588) (join (sound five15592) (sound five15596))))) (join (join (join (sound five15600) (join (sound five15604) (sound five15608))) (join (sound five15612) (join (sound five15616) (sound five15620)))) (join (join (sound five15624) (join (sound five15628) (sound five15632))) (join (sound five15636) (join (sound five15640) (sound five15644)))))) : Span (FastGram.check) 15552 15648) i lo hi
end TuranK4Minus.ShapeChecks7.B162
