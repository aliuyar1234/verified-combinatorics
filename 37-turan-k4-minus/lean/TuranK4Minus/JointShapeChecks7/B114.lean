import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B114
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five14592 : run (JointEval.check .five) 14592 4 = true := by decide +kernel
private theorem five14596 : run (JointEval.check .five) 14596 4 = true := by decide +kernel
private theorem five14600 : run (JointEval.check .five) 14600 4 = true := by decide +kernel
private theorem five14604 : run (JointEval.check .five) 14604 4 = true := by decide +kernel
private theorem five14608 : run (JointEval.check .five) 14608 4 = true := by decide +kernel
private theorem five14612 : run (JointEval.check .five) 14612 4 = true := by decide +kernel
private theorem five14616 : run (JointEval.check .five) 14616 4 = true := by decide +kernel
private theorem five14620 : run (JointEval.check .five) 14620 4 = true := by decide +kernel
private theorem five14624 : run (JointEval.check .five) 14624 4 = true := by decide +kernel
private theorem five14628 : run (JointEval.check .five) 14628 4 = true := by decide +kernel
private theorem five14632 : run (JointEval.check .five) 14632 4 = true := by decide +kernel
private theorem five14636 : run (JointEval.check .five) 14636 4 = true := by decide +kernel
private theorem five14640 : run (JointEval.check .five) 14640 4 = true := by decide +kernel
private theorem five14644 : run (JointEval.check .five) 14644 4 = true := by decide +kernel
private theorem five14648 : run (JointEval.check .five) 14648 4 = true := by decide +kernel
private theorem five14652 : run (JointEval.check .five) 14652 4 = true := by decide +kernel
private theorem five14656 : run (JointEval.check .five) 14656 4 = true := by decide +kernel
private theorem five14660 : run (JointEval.check .five) 14660 4 = true := by decide +kernel
private theorem five14664 : run (JointEval.check .five) 14664 4 = true := by decide +kernel
private theorem five14668 : run (JointEval.check .five) 14668 4 = true := by decide +kernel
private theorem five14672 : run (JointEval.check .five) 14672 4 = true := by decide +kernel
private theorem five14676 : run (JointEval.check .five) 14676 4 = true := by decide +kernel
private theorem five14680 : run (JointEval.check .five) 14680 4 = true := by decide +kernel
private theorem five14684 : run (JointEval.check .five) 14684 4 = true := by decide +kernel
private theorem five14688 : run (JointEval.check .five) 14688 4 = true := by decide +kernel
private theorem five14692 : run (JointEval.check .five) 14692 4 = true := by decide +kernel
private theorem five14696 : run (JointEval.check .five) 14696 4 = true := by decide +kernel
private theorem five14700 : run (JointEval.check .five) 14700 4 = true := by decide +kernel
private theorem five14704 : run (JointEval.check .five) 14704 4 = true := by decide +kernel
private theorem five14708 : run (JointEval.check .five) 14708 4 = true := by decide +kernel
private theorem five14712 : run (JointEval.check .five) 14712 4 = true := by decide +kernel
private theorem five14716 : run (JointEval.check .five) 14716 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 14592 14720 := (join (join (join (join (join (sound five14592) (sound five14596)) (join (sound five14600) (sound five14604))) (join (join (sound five14608) (sound five14612)) (join (sound five14616) (sound five14620)))) (join (join (join (sound five14624) (sound five14628)) (join (sound five14632) (sound five14636))) (join (join (sound five14640) (sound five14644)) (join (sound five14648) (sound five14652))))) (join (join (join (join (sound five14656) (sound five14660)) (join (sound five14664) (sound five14668))) (join (join (sound five14672) (sound five14676)) (join (sound five14680) (sound five14684)))) (join (join (join (sound five14688) (sound five14692)) (join (sound five14696) (sound five14700))) (join (join (sound five14704) (sound five14708)) (join (sound five14712) (sound five14716))))))
end TuranK4Minus.JointShapeChecks7.B114
