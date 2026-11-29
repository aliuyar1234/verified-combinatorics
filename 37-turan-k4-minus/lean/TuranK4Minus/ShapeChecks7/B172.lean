import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B172
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five16512 : run (FastGram.check) 16512 4 = true := by decide +kernel
private theorem five16516 : run (FastGram.check) 16516 4 = true := by decide +kernel
private theorem five16520 : run (FastGram.check) 16520 4 = true := by decide +kernel
private theorem five16524 : run (FastGram.check) 16524 4 = true := by decide +kernel
private theorem five16528 : run (FastGram.check) 16528 4 = true := by decide +kernel
private theorem five16532 : run (FastGram.check) 16532 4 = true := by decide +kernel
private theorem five16536 : run (FastGram.check) 16536 4 = true := by decide +kernel
private theorem five16540 : run (FastGram.check) 16540 4 = true := by decide +kernel
private theorem five16544 : run (FastGram.check) 16544 4 = true := by decide +kernel
private theorem five16548 : run (FastGram.check) 16548 4 = true := by decide +kernel
private theorem five16552 : run (FastGram.check) 16552 4 = true := by decide +kernel
private theorem five16556 : run (FastGram.check) 16556 4 = true := by decide +kernel
private theorem five16560 : run (FastGram.check) 16560 4 = true := by decide +kernel
private theorem five16564 : run (FastGram.check) 16564 4 = true := by decide +kernel
private theorem five16568 : run (FastGram.check) 16568 4 = true := by decide +kernel
private theorem five16572 : run (FastGram.check) 16572 4 = true := by decide +kernel
private theorem five16576 : run (FastGram.check) 16576 4 = true := by decide +kernel
private theorem five16580 : run (FastGram.check) 16580 4 = true := by decide +kernel
private theorem five16584 : run (FastGram.check) 16584 4 = true := by decide +kernel
private theorem five16588 : run (FastGram.check) 16588 4 = true := by decide +kernel
private theorem five16592 : run (FastGram.check) 16592 4 = true := by decide +kernel
private theorem five16596 : run (FastGram.check) 16596 4 = true := by decide +kernel
private theorem five16600 : run (FastGram.check) 16600 4 = true := by decide +kernel
private theorem five16604 : run (FastGram.check) 16604 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 16512 16608 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five16512) (join (sound five16516) (sound five16520))) (join (sound five16524) (join (sound five16528) (sound five16532)))) (join (join (sound five16536) (join (sound five16540) (sound five16544))) (join (sound five16548) (join (sound five16552) (sound five16556))))) (join (join (join (sound five16560) (join (sound five16564) (sound five16568))) (join (sound five16572) (join (sound five16576) (sound five16580)))) (join (join (sound five16584) (join (sound five16588) (sound five16592))) (join (sound five16596) (join (sound five16600) (sound five16604)))))) : Span (FastGram.check) 16512 16608) i lo hi
end TuranK4Minus.ShapeChecks7.B172
