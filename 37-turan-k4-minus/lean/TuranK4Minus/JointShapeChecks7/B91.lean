import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B91
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five11648 : run (JointEval.check .five) 11648 4 = true := by decide +kernel
private theorem five11652 : run (JointEval.check .five) 11652 4 = true := by decide +kernel
private theorem five11656 : run (JointEval.check .five) 11656 4 = true := by decide +kernel
private theorem five11660 : run (JointEval.check .five) 11660 4 = true := by decide +kernel
private theorem five11664 : run (JointEval.check .five) 11664 4 = true := by decide +kernel
private theorem five11668 : run (JointEval.check .five) 11668 4 = true := by decide +kernel
private theorem five11672 : run (JointEval.check .five) 11672 4 = true := by decide +kernel
private theorem five11676 : run (JointEval.check .five) 11676 4 = true := by decide +kernel
private theorem five11680 : run (JointEval.check .five) 11680 4 = true := by decide +kernel
private theorem five11684 : run (JointEval.check .five) 11684 4 = true := by decide +kernel
private theorem five11688 : run (JointEval.check .five) 11688 4 = true := by decide +kernel
private theorem five11692 : run (JointEval.check .five) 11692 4 = true := by decide +kernel
private theorem five11696 : run (JointEval.check .five) 11696 4 = true := by decide +kernel
private theorem five11700 : run (JointEval.check .five) 11700 4 = true := by decide +kernel
private theorem five11704 : run (JointEval.check .five) 11704 4 = true := by decide +kernel
private theorem five11708 : run (JointEval.check .five) 11708 4 = true := by decide +kernel
private theorem five11712 : run (JointEval.check .five) 11712 4 = true := by decide +kernel
private theorem five11716 : run (JointEval.check .five) 11716 4 = true := by decide +kernel
private theorem five11720 : run (JointEval.check .five) 11720 4 = true := by decide +kernel
private theorem five11724 : run (JointEval.check .five) 11724 4 = true := by decide +kernel
private theorem five11728 : run (JointEval.check .five) 11728 4 = true := by decide +kernel
private theorem five11732 : run (JointEval.check .five) 11732 4 = true := by decide +kernel
private theorem five11736 : run (JointEval.check .five) 11736 4 = true := by decide +kernel
private theorem five11740 : run (JointEval.check .five) 11740 4 = true := by decide +kernel
private theorem five11744 : run (JointEval.check .five) 11744 4 = true := by decide +kernel
private theorem five11748 : run (JointEval.check .five) 11748 4 = true := by decide +kernel
private theorem five11752 : run (JointEval.check .five) 11752 4 = true := by decide +kernel
private theorem five11756 : run (JointEval.check .five) 11756 4 = true := by decide +kernel
private theorem five11760 : run (JointEval.check .five) 11760 4 = true := by decide +kernel
private theorem five11764 : run (JointEval.check .five) 11764 4 = true := by decide +kernel
private theorem five11768 : run (JointEval.check .five) 11768 4 = true := by decide +kernel
private theorem five11772 : run (JointEval.check .five) 11772 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 11648 11776 := (join (join (join (join (join (sound five11648) (sound five11652)) (join (sound five11656) (sound five11660))) (join (join (sound five11664) (sound five11668)) (join (sound five11672) (sound five11676)))) (join (join (join (sound five11680) (sound five11684)) (join (sound five11688) (sound five11692))) (join (join (sound five11696) (sound five11700)) (join (sound five11704) (sound five11708))))) (join (join (join (join (sound five11712) (sound five11716)) (join (sound five11720) (sound five11724))) (join (join (sound five11728) (sound five11732)) (join (sound five11736) (sound five11740)))) (join (join (join (sound five11744) (sound five11748)) (join (sound five11752) (sound five11756))) (join (join (sound five11760) (sound five11764)) (join (sound five11768) (sound five11772))))))
end TuranK4Minus.JointShapeChecks7.B91
