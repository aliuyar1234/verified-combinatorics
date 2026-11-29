import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B37
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five3552 : run (FastFive.check .five) 3552 4 = true := by decide +kernel
private theorem five3556 : run (FastFive.check .five) 3556 4 = true := by decide +kernel
private theorem five3560 : run (FastFive.check .five) 3560 4 = true := by decide +kernel
private theorem five3564 : run (FastFive.check .five) 3564 4 = true := by decide +kernel
private theorem five3568 : run (FastFive.check .five) 3568 4 = true := by decide +kernel
private theorem five3572 : run (FastFive.check .five) 3572 4 = true := by decide +kernel
private theorem five3576 : run (FastFive.check .five) 3576 4 = true := by decide +kernel
private theorem five3580 : run (FastFive.check .five) 3580 4 = true := by decide +kernel
private theorem five3584 : run (FastFive.check .five) 3584 4 = true := by decide +kernel
private theorem five3588 : run (FastFive.check .five) 3588 4 = true := by decide +kernel
private theorem five3592 : run (FastFive.check .five) 3592 4 = true := by decide +kernel
private theorem five3596 : run (FastFive.check .five) 3596 4 = true := by decide +kernel
private theorem five3600 : run (FastFive.check .five) 3600 4 = true := by decide +kernel
private theorem five3604 : run (FastFive.check .five) 3604 4 = true := by decide +kernel
private theorem five3608 : run (FastFive.check .five) 3608 4 = true := by decide +kernel
private theorem five3612 : run (FastFive.check .five) 3612 4 = true := by decide +kernel
private theorem five3616 : run (FastFive.check .five) 3616 4 = true := by decide +kernel
private theorem five3620 : run (FastFive.check .five) 3620 4 = true := by decide +kernel
private theorem five3624 : run (FastFive.check .five) 3624 4 = true := by decide +kernel
private theorem five3628 : run (FastFive.check .five) 3628 4 = true := by decide +kernel
private theorem five3632 : run (FastFive.check .five) 3632 4 = true := by decide +kernel
private theorem five3636 : run (FastFive.check .five) 3636 4 = true := by decide +kernel
private theorem five3640 : run (FastFive.check .five) 3640 4 = true := by decide +kernel
private theorem five3644 : run (FastFive.check .five) 3644 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 3552 3648 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five3552) (join (sound five3556) (sound five3560))) (join (sound five3564) (join (sound five3568) (sound five3572)))) (join (join (sound five3576) (join (sound five3580) (sound five3584))) (join (sound five3588) (join (sound five3592) (sound five3596))))) (join (join (join (sound five3600) (join (sound five3604) (sound five3608))) (join (sound five3612) (join (sound five3616) (sound five3620)))) (join (join (sound five3624) (join (sound five3628) (sound five3632))) (join (sound five3636) (join (sound five3640) (sound five3644)))))) : Span (FastFive.check .five) 3552 3648) i lo hi
end TuranK4Minus.ShapeChecks7.B37
