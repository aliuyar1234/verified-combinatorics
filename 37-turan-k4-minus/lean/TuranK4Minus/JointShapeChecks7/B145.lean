import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B145
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five18560 : run (JointEval.check .five) 18560 4 = true := by decide +kernel
private theorem five18564 : run (JointEval.check .five) 18564 4 = true := by decide +kernel
private theorem five18568 : run (JointEval.check .five) 18568 4 = true := by decide +kernel
private theorem five18572 : run (JointEval.check .five) 18572 4 = true := by decide +kernel
private theorem five18576 : run (JointEval.check .five) 18576 4 = true := by decide +kernel
private theorem five18580 : run (JointEval.check .five) 18580 4 = true := by decide +kernel
private theorem five18584 : run (JointEval.check .five) 18584 4 = true := by decide +kernel
private theorem five18588 : run (JointEval.check .five) 18588 4 = true := by decide +kernel
private theorem five18592 : run (JointEval.check .five) 18592 4 = true := by decide +kernel
private theorem five18596 : run (JointEval.check .five) 18596 4 = true := by decide +kernel
private theorem five18600 : run (JointEval.check .five) 18600 4 = true := by decide +kernel
private theorem five18604 : run (JointEval.check .five) 18604 4 = true := by decide +kernel
private theorem five18608 : run (JointEval.check .five) 18608 4 = true := by decide +kernel
private theorem five18612 : run (JointEval.check .five) 18612 4 = true := by decide +kernel
private theorem five18616 : run (JointEval.check .five) 18616 4 = true := by decide +kernel
private theorem five18620 : run (JointEval.check .five) 18620 4 = true := by decide +kernel
private theorem five18624 : run (JointEval.check .five) 18624 4 = true := by decide +kernel
private theorem five18628 : run (JointEval.check .five) 18628 4 = true := by decide +kernel
private theorem five18632 : run (JointEval.check .five) 18632 4 = true := by decide +kernel
private theorem five18636 : run (JointEval.check .five) 18636 4 = true := by decide +kernel
private theorem five18640 : run (JointEval.check .five) 18640 4 = true := by decide +kernel
private theorem five18644 : run (JointEval.check .five) 18644 4 = true := by decide +kernel
private theorem five18648 : run (JointEval.check .five) 18648 4 = true := by decide +kernel
private theorem five18652 : run (JointEval.check .five) 18652 4 = true := by decide +kernel
private theorem five18656 : run (JointEval.check .five) 18656 4 = true := by decide +kernel
private theorem five18660 : run (JointEval.check .five) 18660 4 = true := by decide +kernel
private theorem five18664 : run (JointEval.check .five) 18664 4 = true := by decide +kernel
private theorem five18668 : run (JointEval.check .five) 18668 4 = true := by decide +kernel
private theorem five18672 : run (JointEval.check .five) 18672 4 = true := by decide +kernel
private theorem five18676 : run (JointEval.check .five) 18676 4 = true := by decide +kernel
private theorem five18680 : run (JointEval.check .five) 18680 4 = true := by decide +kernel
private theorem five18684 : run (JointEval.check .five) 18684 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 18560 18688 := (join (join (join (join (join (sound five18560) (sound five18564)) (join (sound five18568) (sound five18572))) (join (join (sound five18576) (sound five18580)) (join (sound five18584) (sound five18588)))) (join (join (join (sound five18592) (sound five18596)) (join (sound five18600) (sound five18604))) (join (join (sound five18608) (sound five18612)) (join (sound five18616) (sound five18620))))) (join (join (join (join (sound five18624) (sound five18628)) (join (sound five18632) (sound five18636))) (join (join (sound five18640) (sound five18644)) (join (sound five18648) (sound five18652)))) (join (join (join (sound five18656) (sound five18660)) (join (sound five18664) (sound five18668))) (join (join (sound five18672) (sound five18676)) (join (sound five18680) (sound five18684))))))
end TuranK4Minus.JointShapeChecks7.B145
