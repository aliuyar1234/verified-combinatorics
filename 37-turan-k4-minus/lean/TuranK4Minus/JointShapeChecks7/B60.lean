import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B60
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five7680 : run (JointEval.check .five) 7680 4 = true := by decide +kernel
private theorem five7684 : run (JointEval.check .five) 7684 4 = true := by decide +kernel
private theorem five7688 : run (JointEval.check .five) 7688 4 = true := by decide +kernel
private theorem five7692 : run (JointEval.check .five) 7692 4 = true := by decide +kernel
private theorem five7696 : run (JointEval.check .five) 7696 4 = true := by decide +kernel
private theorem five7700 : run (JointEval.check .five) 7700 4 = true := by decide +kernel
private theorem five7704 : run (JointEval.check .five) 7704 4 = true := by decide +kernel
private theorem five7708 : run (JointEval.check .five) 7708 4 = true := by decide +kernel
private theorem five7712 : run (JointEval.check .five) 7712 4 = true := by decide +kernel
private theorem five7716 : run (JointEval.check .five) 7716 4 = true := by decide +kernel
private theorem five7720 : run (JointEval.check .five) 7720 4 = true := by decide +kernel
private theorem five7724 : run (JointEval.check .five) 7724 4 = true := by decide +kernel
private theorem five7728 : run (JointEval.check .five) 7728 4 = true := by decide +kernel
private theorem five7732 : run (JointEval.check .five) 7732 4 = true := by decide +kernel
private theorem five7736 : run (JointEval.check .five) 7736 4 = true := by decide +kernel
private theorem five7740 : run (JointEval.check .five) 7740 4 = true := by decide +kernel
private theorem five7744 : run (JointEval.check .five) 7744 4 = true := by decide +kernel
private theorem five7748 : run (JointEval.check .five) 7748 4 = true := by decide +kernel
private theorem five7752 : run (JointEval.check .five) 7752 4 = true := by decide +kernel
private theorem five7756 : run (JointEval.check .five) 7756 4 = true := by decide +kernel
private theorem five7760 : run (JointEval.check .five) 7760 4 = true := by decide +kernel
private theorem five7764 : run (JointEval.check .five) 7764 4 = true := by decide +kernel
private theorem five7768 : run (JointEval.check .five) 7768 4 = true := by decide +kernel
private theorem five7772 : run (JointEval.check .five) 7772 4 = true := by decide +kernel
private theorem five7776 : run (JointEval.check .five) 7776 4 = true := by decide +kernel
private theorem five7780 : run (JointEval.check .five) 7780 4 = true := by decide +kernel
private theorem five7784 : run (JointEval.check .five) 7784 4 = true := by decide +kernel
private theorem five7788 : run (JointEval.check .five) 7788 4 = true := by decide +kernel
private theorem five7792 : run (JointEval.check .five) 7792 4 = true := by decide +kernel
private theorem five7796 : run (JointEval.check .five) 7796 4 = true := by decide +kernel
private theorem five7800 : run (JointEval.check .five) 7800 4 = true := by decide +kernel
private theorem five7804 : run (JointEval.check .five) 7804 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 7680 7808 := (join (join (join (join (join (sound five7680) (sound five7684)) (join (sound five7688) (sound five7692))) (join (join (sound five7696) (sound five7700)) (join (sound five7704) (sound five7708)))) (join (join (join (sound five7712) (sound five7716)) (join (sound five7720) (sound five7724))) (join (join (sound five7728) (sound five7732)) (join (sound five7736) (sound five7740))))) (join (join (join (join (sound five7744) (sound five7748)) (join (sound five7752) (sound five7756))) (join (join (sound five7760) (sound five7764)) (join (sound five7768) (sound five7772)))) (join (join (join (sound five7776) (sound five7780)) (join (sound five7784) (sound five7788))) (join (join (sound five7792) (sound five7796)) (join (sound five7800) (sound five7804))))))
end TuranK4Minus.JointShapeChecks7.B60
