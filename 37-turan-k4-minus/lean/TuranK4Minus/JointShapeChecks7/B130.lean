import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B130
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five16640 : run (JointEval.check .five) 16640 4 = true := by decide +kernel
private theorem five16644 : run (JointEval.check .five) 16644 4 = true := by decide +kernel
private theorem five16648 : run (JointEval.check .five) 16648 4 = true := by decide +kernel
private theorem five16652 : run (JointEval.check .five) 16652 4 = true := by decide +kernel
private theorem five16656 : run (JointEval.check .five) 16656 4 = true := by decide +kernel
private theorem five16660 : run (JointEval.check .five) 16660 4 = true := by decide +kernel
private theorem five16664 : run (JointEval.check .five) 16664 4 = true := by decide +kernel
private theorem five16668 : run (JointEval.check .five) 16668 4 = true := by decide +kernel
private theorem five16672 : run (JointEval.check .five) 16672 4 = true := by decide +kernel
private theorem five16676 : run (JointEval.check .five) 16676 4 = true := by decide +kernel
private theorem five16680 : run (JointEval.check .five) 16680 4 = true := by decide +kernel
private theorem five16684 : run (JointEval.check .five) 16684 4 = true := by decide +kernel
private theorem five16688 : run (JointEval.check .five) 16688 4 = true := by decide +kernel
private theorem five16692 : run (JointEval.check .five) 16692 4 = true := by decide +kernel
private theorem five16696 : run (JointEval.check .five) 16696 4 = true := by decide +kernel
private theorem five16700 : run (JointEval.check .five) 16700 4 = true := by decide +kernel
private theorem five16704 : run (JointEval.check .five) 16704 4 = true := by decide +kernel
private theorem five16708 : run (JointEval.check .five) 16708 4 = true := by decide +kernel
private theorem five16712 : run (JointEval.check .five) 16712 4 = true := by decide +kernel
private theorem five16716 : run (JointEval.check .five) 16716 4 = true := by decide +kernel
private theorem five16720 : run (JointEval.check .five) 16720 4 = true := by decide +kernel
private theorem five16724 : run (JointEval.check .five) 16724 4 = true := by decide +kernel
private theorem five16728 : run (JointEval.check .five) 16728 4 = true := by decide +kernel
private theorem five16732 : run (JointEval.check .five) 16732 4 = true := by decide +kernel
private theorem five16736 : run (JointEval.check .five) 16736 4 = true := by decide +kernel
private theorem five16740 : run (JointEval.check .five) 16740 4 = true := by decide +kernel
private theorem five16744 : run (JointEval.check .five) 16744 4 = true := by decide +kernel
private theorem five16748 : run (JointEval.check .five) 16748 4 = true := by decide +kernel
private theorem five16752 : run (JointEval.check .five) 16752 4 = true := by decide +kernel
private theorem five16756 : run (JointEval.check .five) 16756 4 = true := by decide +kernel
private theorem five16760 : run (JointEval.check .five) 16760 4 = true := by decide +kernel
private theorem five16764 : run (JointEval.check .five) 16764 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 16640 16768 := (join (join (join (join (join (sound five16640) (sound five16644)) (join (sound five16648) (sound five16652))) (join (join (sound five16656) (sound five16660)) (join (sound five16664) (sound five16668)))) (join (join (join (sound five16672) (sound five16676)) (join (sound five16680) (sound five16684))) (join (join (sound five16688) (sound five16692)) (join (sound five16696) (sound five16700))))) (join (join (join (join (sound five16704) (sound five16708)) (join (sound five16712) (sound five16716))) (join (join (sound five16720) (sound five16724)) (join (sound five16728) (sound five16732)))) (join (join (join (sound five16736) (sound five16740)) (join (sound five16744) (sound five16748))) (join (join (sound five16752) (sound five16756)) (join (sound five16760) (sound five16764))))))
end TuranK4Minus.JointShapeChecks7.B130
