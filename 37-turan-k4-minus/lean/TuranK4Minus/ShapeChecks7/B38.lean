import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B38
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five3648 : run (FastFive.check .five) 3648 4 = true := by decide +kernel
private theorem five3652 : run (FastFive.check .five) 3652 4 = true := by decide +kernel
private theorem five3656 : run (FastFive.check .five) 3656 4 = true := by decide +kernel
private theorem five3660 : run (FastFive.check .five) 3660 4 = true := by decide +kernel
private theorem five3664 : run (FastFive.check .five) 3664 4 = true := by decide +kernel
private theorem five3668 : run (FastFive.check .five) 3668 4 = true := by decide +kernel
private theorem five3672 : run (FastFive.check .five) 3672 4 = true := by decide +kernel
private theorem five3676 : run (FastFive.check .five) 3676 4 = true := by decide +kernel
private theorem five3680 : run (FastFive.check .five) 3680 4 = true := by decide +kernel
private theorem five3684 : run (FastFive.check .five) 3684 4 = true := by decide +kernel
private theorem five3688 : run (FastFive.check .five) 3688 4 = true := by decide +kernel
private theorem five3692 : run (FastFive.check .five) 3692 4 = true := by decide +kernel
private theorem five3696 : run (FastFive.check .five) 3696 4 = true := by decide +kernel
private theorem five3700 : run (FastFive.check .five) 3700 4 = true := by decide +kernel
private theorem five3704 : run (FastFive.check .five) 3704 4 = true := by decide +kernel
private theorem five3708 : run (FastFive.check .five) 3708 4 = true := by decide +kernel
private theorem five3712 : run (FastFive.check .five) 3712 4 = true := by decide +kernel
private theorem five3716 : run (FastFive.check .five) 3716 4 = true := by decide +kernel
private theorem five3720 : run (FastFive.check .five) 3720 4 = true := by decide +kernel
private theorem five3724 : run (FastFive.check .five) 3724 4 = true := by decide +kernel
private theorem five3728 : run (FastFive.check .five) 3728 4 = true := by decide +kernel
private theorem five3732 : run (FastFive.check .five) 3732 4 = true := by decide +kernel
private theorem five3736 : run (FastFive.check .five) 3736 4 = true := by decide +kernel
private theorem five3740 : run (FastFive.check .five) 3740 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 3648 3744 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five3648) (join (sound five3652) (sound five3656))) (join (sound five3660) (join (sound five3664) (sound five3668)))) (join (join (sound five3672) (join (sound five3676) (sound five3680))) (join (sound five3684) (join (sound five3688) (sound five3692))))) (join (join (join (sound five3696) (join (sound five3700) (sound five3704))) (join (sound five3708) (join (sound five3712) (sound five3716)))) (join (join (sound five3720) (join (sound five3724) (sound five3728))) (join (sound five3732) (join (sound five3736) (sound five3740)))))) : Span (FastFive.check .five) 3648 3744) i lo hi
end TuranK4Minus.ShapeChecks7.B38
