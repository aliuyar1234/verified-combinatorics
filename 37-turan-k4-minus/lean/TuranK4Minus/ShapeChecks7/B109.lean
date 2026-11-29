import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B109
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five10464 : run (FastGram.check) 10464 4 = true := by decide +kernel
private theorem five10468 : run (FastGram.check) 10468 4 = true := by decide +kernel
private theorem five10472 : run (FastGram.check) 10472 4 = true := by decide +kernel
private theorem five10476 : run (FastGram.check) 10476 4 = true := by decide +kernel
private theorem five10480 : run (FastGram.check) 10480 4 = true := by decide +kernel
private theorem five10484 : run (FastGram.check) 10484 4 = true := by decide +kernel
private theorem five10488 : run (FastGram.check) 10488 4 = true := by decide +kernel
private theorem five10492 : run (FastGram.check) 10492 4 = true := by decide +kernel
private theorem five10496 : run (FastGram.check) 10496 4 = true := by decide +kernel
private theorem five10500 : run (FastGram.check) 10500 4 = true := by decide +kernel
private theorem five10504 : run (FastGram.check) 10504 4 = true := by decide +kernel
private theorem five10508 : run (FastGram.check) 10508 4 = true := by decide +kernel
private theorem five10512 : run (FastGram.check) 10512 4 = true := by decide +kernel
private theorem five10516 : run (FastGram.check) 10516 4 = true := by decide +kernel
private theorem five10520 : run (FastGram.check) 10520 4 = true := by decide +kernel
private theorem five10524 : run (FastGram.check) 10524 4 = true := by decide +kernel
private theorem five10528 : run (FastGram.check) 10528 4 = true := by decide +kernel
private theorem five10532 : run (FastGram.check) 10532 4 = true := by decide +kernel
private theorem five10536 : run (FastGram.check) 10536 4 = true := by decide +kernel
private theorem five10540 : run (FastGram.check) 10540 4 = true := by decide +kernel
private theorem five10544 : run (FastGram.check) 10544 4 = true := by decide +kernel
private theorem five10548 : run (FastGram.check) 10548 4 = true := by decide +kernel
private theorem five10552 : run (FastGram.check) 10552 4 = true := by decide +kernel
private theorem five10556 : run (FastGram.check) 10556 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 10464 10560 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five10464) (join (sound five10468) (sound five10472))) (join (sound five10476) (join (sound five10480) (sound five10484)))) (join (join (sound five10488) (join (sound five10492) (sound five10496))) (join (sound five10500) (join (sound five10504) (sound five10508))))) (join (join (join (sound five10512) (join (sound five10516) (sound five10520))) (join (sound five10524) (join (sound five10528) (sound five10532)))) (join (join (sound five10536) (join (sound five10540) (sound five10544))) (join (sound five10548) (join (sound five10552) (sound five10556)))))) : Span (FastGram.check) 10464 10560) i lo hi
end TuranK4Minus.ShapeChecks7.B109
