import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B131
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five12576 : run (FastGram.check) 12576 4 = true := by decide +kernel
private theorem five12580 : run (FastGram.check) 12580 4 = true := by decide +kernel
private theorem five12584 : run (FastGram.check) 12584 4 = true := by decide +kernel
private theorem five12588 : run (FastGram.check) 12588 4 = true := by decide +kernel
private theorem five12592 : run (FastGram.check) 12592 4 = true := by decide +kernel
private theorem five12596 : run (FastGram.check) 12596 4 = true := by decide +kernel
private theorem five12600 : run (FastGram.check) 12600 4 = true := by decide +kernel
private theorem five12604 : run (FastGram.check) 12604 4 = true := by decide +kernel
private theorem five12608 : run (FastGram.check) 12608 4 = true := by decide +kernel
private theorem five12612 : run (FastGram.check) 12612 4 = true := by decide +kernel
private theorem five12616 : run (FastGram.check) 12616 4 = true := by decide +kernel
private theorem five12620 : run (FastGram.check) 12620 4 = true := by decide +kernel
private theorem five12624 : run (FastGram.check) 12624 4 = true := by decide +kernel
private theorem five12628 : run (FastGram.check) 12628 4 = true := by decide +kernel
private theorem five12632 : run (FastGram.check) 12632 4 = true := by decide +kernel
private theorem five12636 : run (FastGram.check) 12636 4 = true := by decide +kernel
private theorem five12640 : run (FastGram.check) 12640 4 = true := by decide +kernel
private theorem five12644 : run (FastGram.check) 12644 4 = true := by decide +kernel
private theorem five12648 : run (FastGram.check) 12648 4 = true := by decide +kernel
private theorem five12652 : run (FastGram.check) 12652 4 = true := by decide +kernel
private theorem five12656 : run (FastGram.check) 12656 4 = true := by decide +kernel
private theorem five12660 : run (FastGram.check) 12660 4 = true := by decide +kernel
private theorem five12664 : run (FastGram.check) 12664 4 = true := by decide +kernel
private theorem five12668 : run (FastGram.check) 12668 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 12576 12672 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five12576) (join (sound five12580) (sound five12584))) (join (sound five12588) (join (sound five12592) (sound five12596)))) (join (join (sound five12600) (join (sound five12604) (sound five12608))) (join (sound five12612) (join (sound five12616) (sound five12620))))) (join (join (join (sound five12624) (join (sound five12628) (sound five12632))) (join (sound five12636) (join (sound five12640) (sound five12644)))) (join (join (sound five12648) (join (sound five12652) (sound five12656))) (join (sound five12660) (join (sound five12664) (sound five12668)))))) : Span (FastGram.check) 12576 12672) i lo hi
end TuranK4Minus.ShapeChecks7.B131
