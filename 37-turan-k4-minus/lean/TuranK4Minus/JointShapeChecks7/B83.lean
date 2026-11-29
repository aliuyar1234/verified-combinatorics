import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B83
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five10624 : run (JointEval.check .five) 10624 4 = true := by decide +kernel
private theorem five10628 : run (JointEval.check .five) 10628 4 = true := by decide +kernel
private theorem five10632 : run (JointEval.check .five) 10632 4 = true := by decide +kernel
private theorem five10636 : run (JointEval.check .five) 10636 4 = true := by decide +kernel
private theorem five10640 : run (JointEval.check .five) 10640 4 = true := by decide +kernel
private theorem five10644 : run (JointEval.check .five) 10644 4 = true := by decide +kernel
private theorem five10648 : run (JointEval.check .five) 10648 4 = true := by decide +kernel
private theorem five10652 : run (JointEval.check .five) 10652 4 = true := by decide +kernel
private theorem five10656 : run (JointEval.check .five) 10656 4 = true := by decide +kernel
private theorem five10660 : run (JointEval.check .five) 10660 4 = true := by decide +kernel
private theorem five10664 : run (JointEval.check .five) 10664 4 = true := by decide +kernel
private theorem five10668 : run (JointEval.check .five) 10668 4 = true := by decide +kernel
private theorem five10672 : run (JointEval.check .five) 10672 4 = true := by decide +kernel
private theorem five10676 : run (JointEval.check .five) 10676 4 = true := by decide +kernel
private theorem five10680 : run (JointEval.check .five) 10680 4 = true := by decide +kernel
private theorem five10684 : run (JointEval.check .five) 10684 4 = true := by decide +kernel
private theorem five10688 : run (JointEval.check .five) 10688 4 = true := by decide +kernel
private theorem five10692 : run (JointEval.check .five) 10692 4 = true := by decide +kernel
private theorem five10696 : run (JointEval.check .five) 10696 4 = true := by decide +kernel
private theorem five10700 : run (JointEval.check .five) 10700 4 = true := by decide +kernel
private theorem five10704 : run (JointEval.check .five) 10704 4 = true := by decide +kernel
private theorem five10708 : run (JointEval.check .five) 10708 4 = true := by decide +kernel
private theorem five10712 : run (JointEval.check .five) 10712 4 = true := by decide +kernel
private theorem five10716 : run (JointEval.check .five) 10716 4 = true := by decide +kernel
private theorem five10720 : run (JointEval.check .five) 10720 4 = true := by decide +kernel
private theorem five10724 : run (JointEval.check .five) 10724 4 = true := by decide +kernel
private theorem five10728 : run (JointEval.check .five) 10728 4 = true := by decide +kernel
private theorem five10732 : run (JointEval.check .five) 10732 4 = true := by decide +kernel
private theorem five10736 : run (JointEval.check .five) 10736 4 = true := by decide +kernel
private theorem five10740 : run (JointEval.check .five) 10740 4 = true := by decide +kernel
private theorem five10744 : run (JointEval.check .five) 10744 4 = true := by decide +kernel
private theorem five10748 : run (JointEval.check .five) 10748 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 10624 10752 := (join (join (join (join (join (sound five10624) (sound five10628)) (join (sound five10632) (sound five10636))) (join (join (sound five10640) (sound five10644)) (join (sound five10648) (sound five10652)))) (join (join (join (sound five10656) (sound five10660)) (join (sound five10664) (sound five10668))) (join (join (sound five10672) (sound five10676)) (join (sound five10680) (sound five10684))))) (join (join (join (join (sound five10688) (sound five10692)) (join (sound five10696) (sound five10700))) (join (join (sound five10704) (sound five10708)) (join (sound five10712) (sound five10716)))) (join (join (join (sound five10720) (sound five10724)) (join (sound five10728) (sound five10732))) (join (join (sound five10736) (sound five10740)) (join (sound five10744) (sound five10748))))))
end TuranK4Minus.JointShapeChecks7.B83
