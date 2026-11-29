import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B107
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five13696 : run (JointEval.check .five) 13696 4 = true := by decide +kernel
private theorem five13700 : run (JointEval.check .five) 13700 4 = true := by decide +kernel
private theorem five13704 : run (JointEval.check .five) 13704 4 = true := by decide +kernel
private theorem five13708 : run (JointEval.check .five) 13708 4 = true := by decide +kernel
private theorem five13712 : run (JointEval.check .five) 13712 4 = true := by decide +kernel
private theorem five13716 : run (JointEval.check .five) 13716 4 = true := by decide +kernel
private theorem five13720 : run (JointEval.check .five) 13720 4 = true := by decide +kernel
private theorem five13724 : run (JointEval.check .five) 13724 4 = true := by decide +kernel
private theorem five13728 : run (JointEval.check .five) 13728 4 = true := by decide +kernel
private theorem five13732 : run (JointEval.check .five) 13732 4 = true := by decide +kernel
private theorem five13736 : run (JointEval.check .five) 13736 4 = true := by decide +kernel
private theorem five13740 : run (JointEval.check .five) 13740 4 = true := by decide +kernel
private theorem five13744 : run (JointEval.check .five) 13744 4 = true := by decide +kernel
private theorem five13748 : run (JointEval.check .five) 13748 4 = true := by decide +kernel
private theorem five13752 : run (JointEval.check .five) 13752 4 = true := by decide +kernel
private theorem five13756 : run (JointEval.check .five) 13756 4 = true := by decide +kernel
private theorem five13760 : run (JointEval.check .five) 13760 4 = true := by decide +kernel
private theorem five13764 : run (JointEval.check .five) 13764 4 = true := by decide +kernel
private theorem five13768 : run (JointEval.check .five) 13768 4 = true := by decide +kernel
private theorem five13772 : run (JointEval.check .five) 13772 4 = true := by decide +kernel
private theorem five13776 : run (JointEval.check .five) 13776 4 = true := by decide +kernel
private theorem five13780 : run (JointEval.check .five) 13780 4 = true := by decide +kernel
private theorem five13784 : run (JointEval.check .five) 13784 4 = true := by decide +kernel
private theorem five13788 : run (JointEval.check .five) 13788 4 = true := by decide +kernel
private theorem five13792 : run (JointEval.check .five) 13792 4 = true := by decide +kernel
private theorem five13796 : run (JointEval.check .five) 13796 4 = true := by decide +kernel
private theorem five13800 : run (JointEval.check .five) 13800 4 = true := by decide +kernel
private theorem five13804 : run (JointEval.check .five) 13804 4 = true := by decide +kernel
private theorem five13808 : run (JointEval.check .five) 13808 4 = true := by decide +kernel
private theorem five13812 : run (JointEval.check .five) 13812 4 = true := by decide +kernel
private theorem five13816 : run (JointEval.check .five) 13816 4 = true := by decide +kernel
private theorem five13820 : run (JointEval.check .five) 13820 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 13696 13824 := (join (join (join (join (join (sound five13696) (sound five13700)) (join (sound five13704) (sound five13708))) (join (join (sound five13712) (sound five13716)) (join (sound five13720) (sound five13724)))) (join (join (join (sound five13728) (sound five13732)) (join (sound five13736) (sound five13740))) (join (join (sound five13744) (sound five13748)) (join (sound five13752) (sound five13756))))) (join (join (join (join (sound five13760) (sound five13764)) (join (sound five13768) (sound five13772))) (join (join (sound five13776) (sound five13780)) (join (sound five13784) (sound five13788)))) (join (join (join (sound five13792) (sound five13796)) (join (sound five13800) (sound five13804))) (join (join (sound five13808) (sound five13812)) (join (sound five13816) (sound five13820))))))
end TuranK4Minus.JointShapeChecks7.B107
