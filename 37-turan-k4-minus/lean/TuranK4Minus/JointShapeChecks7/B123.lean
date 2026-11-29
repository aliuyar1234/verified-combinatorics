import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B123
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five15744 : run (JointEval.check .five) 15744 4 = true := by decide +kernel
private theorem five15748 : run (JointEval.check .five) 15748 4 = true := by decide +kernel
private theorem five15752 : run (JointEval.check .five) 15752 4 = true := by decide +kernel
private theorem five15756 : run (JointEval.check .five) 15756 4 = true := by decide +kernel
private theorem five15760 : run (JointEval.check .five) 15760 4 = true := by decide +kernel
private theorem five15764 : run (JointEval.check .five) 15764 4 = true := by decide +kernel
private theorem five15768 : run (JointEval.check .five) 15768 4 = true := by decide +kernel
private theorem five15772 : run (JointEval.check .five) 15772 4 = true := by decide +kernel
private theorem five15776 : run (JointEval.check .five) 15776 4 = true := by decide +kernel
private theorem five15780 : run (JointEval.check .five) 15780 4 = true := by decide +kernel
private theorem five15784 : run (JointEval.check .five) 15784 4 = true := by decide +kernel
private theorem five15788 : run (JointEval.check .five) 15788 4 = true := by decide +kernel
private theorem five15792 : run (JointEval.check .five) 15792 4 = true := by decide +kernel
private theorem five15796 : run (JointEval.check .five) 15796 4 = true := by decide +kernel
private theorem five15800 : run (JointEval.check .five) 15800 4 = true := by decide +kernel
private theorem five15804 : run (JointEval.check .five) 15804 4 = true := by decide +kernel
private theorem five15808 : run (JointEval.check .five) 15808 4 = true := by decide +kernel
private theorem five15812 : run (JointEval.check .five) 15812 4 = true := by decide +kernel
private theorem five15816 : run (JointEval.check .five) 15816 4 = true := by decide +kernel
private theorem five15820 : run (JointEval.check .five) 15820 4 = true := by decide +kernel
private theorem five15824 : run (JointEval.check .five) 15824 4 = true := by decide +kernel
private theorem five15828 : run (JointEval.check .five) 15828 4 = true := by decide +kernel
private theorem five15832 : run (JointEval.check .five) 15832 4 = true := by decide +kernel
private theorem five15836 : run (JointEval.check .five) 15836 4 = true := by decide +kernel
private theorem five15840 : run (JointEval.check .five) 15840 4 = true := by decide +kernel
private theorem five15844 : run (JointEval.check .five) 15844 4 = true := by decide +kernel
private theorem five15848 : run (JointEval.check .five) 15848 4 = true := by decide +kernel
private theorem five15852 : run (JointEval.check .five) 15852 4 = true := by decide +kernel
private theorem five15856 : run (JointEval.check .five) 15856 4 = true := by decide +kernel
private theorem five15860 : run (JointEval.check .five) 15860 4 = true := by decide +kernel
private theorem five15864 : run (JointEval.check .five) 15864 4 = true := by decide +kernel
private theorem five15868 : run (JointEval.check .five) 15868 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 15744 15872 := (join (join (join (join (join (sound five15744) (sound five15748)) (join (sound five15752) (sound five15756))) (join (join (sound five15760) (sound five15764)) (join (sound five15768) (sound five15772)))) (join (join (join (sound five15776) (sound five15780)) (join (sound five15784) (sound five15788))) (join (join (sound five15792) (sound five15796)) (join (sound five15800) (sound five15804))))) (join (join (join (join (sound five15808) (sound five15812)) (join (sound five15816) (sound five15820))) (join (join (sound five15824) (sound five15828)) (join (sound five15832) (sound five15836)))) (join (join (join (sound five15840) (sound five15844)) (join (sound five15848) (sound five15852))) (join (join (sound five15856) (sound five15860)) (join (sound five15864) (sound five15868))))))
end TuranK4Minus.JointShapeChecks7.B123
