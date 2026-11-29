import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B203
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five19488 : run (FastGram.check) 19488 4 = true := by decide +kernel
private theorem five19492 : run (FastGram.check) 19492 4 = true := by decide +kernel
private theorem five19496 : run (FastGram.check) 19496 4 = true := by decide +kernel
private theorem five19500 : run (FastGram.check) 19500 4 = true := by decide +kernel
private theorem five19504 : run (FastGram.check) 19504 4 = true := by decide +kernel
private theorem five19508 : run (FastGram.check) 19508 4 = true := by decide +kernel
private theorem five19512 : run (FastGram.check) 19512 4 = true := by decide +kernel
private theorem five19516 : run (FastGram.check) 19516 4 = true := by decide +kernel
private theorem five19520 : run (FastGram.check) 19520 4 = true := by decide +kernel
private theorem five19524 : run (FastGram.check) 19524 4 = true := by decide +kernel
private theorem five19528 : run (FastGram.check) 19528 4 = true := by decide +kernel
private theorem five19532 : run (FastGram.check) 19532 4 = true := by decide +kernel
private theorem five19536 : run (FastGram.check) 19536 4 = true := by decide +kernel
private theorem five19540 : run (FastGram.check) 19540 4 = true := by decide +kernel
private theorem five19544 : run (FastGram.check) 19544 4 = true := by decide +kernel
private theorem five19548 : run (FastGram.check) 19548 4 = true := by decide +kernel
private theorem five19552 : run (FastGram.check) 19552 4 = true := by decide +kernel
private theorem five19556 : run (FastGram.check) 19556 4 = true := by decide +kernel
private theorem five19560 : run (FastGram.check) 19560 4 = true := by decide +kernel
private theorem five19564 : run (FastGram.check) 19564 4 = true := by decide +kernel
private theorem five19568 : run (FastGram.check) 19568 4 = true := by decide +kernel
private theorem five19572 : run (FastGram.check) 19572 4 = true := by decide +kernel
private theorem five19576 : run (FastGram.check) 19576 4 = true := by decide +kernel
private theorem five19580 : run (FastGram.check) 19580 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 19488 19584 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five19488) (join (sound five19492) (sound five19496))) (join (sound five19500) (join (sound five19504) (sound five19508)))) (join (join (sound five19512) (join (sound five19516) (sound five19520))) (join (sound five19524) (join (sound five19528) (sound five19532))))) (join (join (join (sound five19536) (join (sound five19540) (sound five19544))) (join (sound five19548) (join (sound five19552) (sound five19556)))) (join (join (sound five19560) (join (sound five19564) (sound five19568))) (join (sound five19572) (join (sound five19576) (sound five19580)))))) : Span (FastGram.check) 19488 19584) i lo hi
end TuranK4Minus.ShapeChecks7.B203
