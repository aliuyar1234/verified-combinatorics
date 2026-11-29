import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B28
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five3584 : run (JointEval.check .five) 3584 4 = true := by decide +kernel
private theorem five3588 : run (JointEval.check .five) 3588 4 = true := by decide +kernel
private theorem five3592 : run (JointEval.check .five) 3592 4 = true := by decide +kernel
private theorem five3596 : run (JointEval.check .five) 3596 4 = true := by decide +kernel
private theorem five3600 : run (JointEval.check .five) 3600 4 = true := by decide +kernel
private theorem five3604 : run (JointEval.check .five) 3604 4 = true := by decide +kernel
private theorem five3608 : run (JointEval.check .five) 3608 4 = true := by decide +kernel
private theorem five3612 : run (JointEval.check .five) 3612 4 = true := by decide +kernel
private theorem five3616 : run (JointEval.check .five) 3616 4 = true := by decide +kernel
private theorem five3620 : run (JointEval.check .five) 3620 4 = true := by decide +kernel
private theorem five3624 : run (JointEval.check .five) 3624 4 = true := by decide +kernel
private theorem five3628 : run (JointEval.check .five) 3628 4 = true := by decide +kernel
private theorem five3632 : run (JointEval.check .five) 3632 4 = true := by decide +kernel
private theorem five3636 : run (JointEval.check .five) 3636 4 = true := by decide +kernel
private theorem five3640 : run (JointEval.check .five) 3640 4 = true := by decide +kernel
private theorem five3644 : run (JointEval.check .five) 3644 4 = true := by decide +kernel
private theorem five3648 : run (JointEval.check .five) 3648 4 = true := by decide +kernel
private theorem five3652 : run (JointEval.check .five) 3652 4 = true := by decide +kernel
private theorem five3656 : run (JointEval.check .five) 3656 4 = true := by decide +kernel
private theorem five3660 : run (JointEval.check .five) 3660 4 = true := by decide +kernel
private theorem five3664 : run (JointEval.check .five) 3664 4 = true := by decide +kernel
private theorem five3668 : run (JointEval.check .five) 3668 4 = true := by decide +kernel
private theorem five3672 : run (JointEval.check .five) 3672 4 = true := by decide +kernel
private theorem five3676 : run (JointEval.check .five) 3676 4 = true := by decide +kernel
private theorem five3680 : run (JointEval.check .five) 3680 4 = true := by decide +kernel
private theorem five3684 : run (JointEval.check .five) 3684 4 = true := by decide +kernel
private theorem five3688 : run (JointEval.check .five) 3688 4 = true := by decide +kernel
private theorem five3692 : run (JointEval.check .five) 3692 4 = true := by decide +kernel
private theorem five3696 : run (JointEval.check .five) 3696 4 = true := by decide +kernel
private theorem five3700 : run (JointEval.check .five) 3700 4 = true := by decide +kernel
private theorem five3704 : run (JointEval.check .five) 3704 4 = true := by decide +kernel
private theorem five3708 : run (JointEval.check .five) 3708 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 3584 3712 := (join (join (join (join (join (sound five3584) (sound five3588)) (join (sound five3592) (sound five3596))) (join (join (sound five3600) (sound five3604)) (join (sound five3608) (sound five3612)))) (join (join (join (sound five3616) (sound five3620)) (join (sound five3624) (sound five3628))) (join (join (sound five3632) (sound five3636)) (join (sound five3640) (sound five3644))))) (join (join (join (join (sound five3648) (sound five3652)) (join (sound five3656) (sound five3660))) (join (join (sound five3664) (sound five3668)) (join (sound five3672) (sound five3676)))) (join (join (join (sound five3680) (sound five3684)) (join (sound five3688) (sound five3692))) (join (join (sound five3696) (sound five3700)) (join (sound five3704) (sound five3708))))))
end TuranK4Minus.JointShapeChecks7.B28
