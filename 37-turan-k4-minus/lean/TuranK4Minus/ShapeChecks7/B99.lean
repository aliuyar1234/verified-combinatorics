import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B99
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five9504 : run (FastFive.check .five) 9504 4 = true := by decide +kernel
private theorem five9508 : run (FastFive.check .five) 9508 4 = true := by decide +kernel
private theorem five9512 : run (FastFive.check .five) 9512 4 = true := by decide +kernel
private theorem five9516 : run (FastFive.check .five) 9516 4 = true := by decide +kernel
private theorem five9520 : run (FastFive.check .five) 9520 4 = true := by decide +kernel
private theorem five9524 : run (FastFive.check .five) 9524 4 = true := by decide +kernel
private theorem five9528 : run (FastFive.check .five) 9528 4 = true := by decide +kernel
private theorem five9532 : run (FastFive.check .five) 9532 4 = true := by decide +kernel
private theorem five9536 : run (FastFive.check .five) 9536 4 = true := by decide +kernel
private theorem five9540 : run (FastFive.check .five) 9540 4 = true := by decide +kernel
private theorem five9544 : run (FastFive.check .five) 9544 4 = true := by decide +kernel
private theorem five9548 : run (FastFive.check .five) 9548 4 = true := by decide +kernel
private theorem five9552 : run (FastFive.check .five) 9552 4 = true := by decide +kernel
private theorem five9556 : run (FastFive.check .five) 9556 4 = true := by decide +kernel
private theorem five9560 : run (FastFive.check .five) 9560 4 = true := by decide +kernel
private theorem five9564 : run (FastFive.check .five) 9564 4 = true := by decide +kernel
private theorem five9568 : run (FastFive.check .five) 9568 4 = true := by decide +kernel
private theorem five9572 : run (FastFive.check .five) 9572 4 = true := by decide +kernel
private theorem five9576 : run (FastFive.check .five) 9576 4 = true := by decide +kernel
private theorem five9580 : run (FastFive.check .five) 9580 4 = true := by decide +kernel
private theorem five9584 : run (FastFive.check .five) 9584 4 = true := by decide +kernel
private theorem five9588 : run (FastFive.check .five) 9588 4 = true := by decide +kernel
private theorem five9592 : run (FastFive.check .five) 9592 4 = true := by decide +kernel
private theorem five9596 : run (FastFive.check .five) 9596 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 9504 9600 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five9504) (join (sound five9508) (sound five9512))) (join (sound five9516) (join (sound five9520) (sound five9524)))) (join (join (sound five9528) (join (sound five9532) (sound five9536))) (join (sound five9540) (join (sound five9544) (sound five9548))))) (join (join (join (sound five9552) (join (sound five9556) (sound five9560))) (join (sound five9564) (join (sound five9568) (sound five9572)))) (join (join (sound five9576) (join (sound five9580) (sound five9584))) (join (sound five9588) (join (sound five9592) (sound five9596)))))) : Span (FastFive.check .five) 9504 9600) i lo hi
end TuranK4Minus.ShapeChecks7.B99
