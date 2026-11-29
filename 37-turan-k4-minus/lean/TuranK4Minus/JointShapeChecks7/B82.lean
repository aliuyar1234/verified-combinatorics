import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B82
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five10496 : run (JointEval.check .five) 10496 4 = true := by decide +kernel
private theorem five10500 : run (JointEval.check .five) 10500 4 = true := by decide +kernel
private theorem five10504 : run (JointEval.check .five) 10504 4 = true := by decide +kernel
private theorem five10508 : run (JointEval.check .five) 10508 4 = true := by decide +kernel
private theorem five10512 : run (JointEval.check .five) 10512 4 = true := by decide +kernel
private theorem five10516 : run (JointEval.check .five) 10516 4 = true := by decide +kernel
private theorem five10520 : run (JointEval.check .five) 10520 4 = true := by decide +kernel
private theorem five10524 : run (JointEval.check .five) 10524 4 = true := by decide +kernel
private theorem five10528 : run (JointEval.check .five) 10528 4 = true := by decide +kernel
private theorem five10532 : run (JointEval.check .five) 10532 4 = true := by decide +kernel
private theorem five10536 : run (JointEval.check .five) 10536 4 = true := by decide +kernel
private theorem five10540 : run (JointEval.check .five) 10540 4 = true := by decide +kernel
private theorem five10544 : run (JointEval.check .five) 10544 4 = true := by decide +kernel
private theorem five10548 : run (JointEval.check .five) 10548 4 = true := by decide +kernel
private theorem five10552 : run (JointEval.check .five) 10552 4 = true := by decide +kernel
private theorem five10556 : run (JointEval.check .five) 10556 4 = true := by decide +kernel
private theorem five10560 : run (JointEval.check .five) 10560 4 = true := by decide +kernel
private theorem five10564 : run (JointEval.check .five) 10564 4 = true := by decide +kernel
private theorem five10568 : run (JointEval.check .five) 10568 4 = true := by decide +kernel
private theorem five10572 : run (JointEval.check .five) 10572 4 = true := by decide +kernel
private theorem five10576 : run (JointEval.check .five) 10576 4 = true := by decide +kernel
private theorem five10580 : run (JointEval.check .five) 10580 4 = true := by decide +kernel
private theorem five10584 : run (JointEval.check .five) 10584 4 = true := by decide +kernel
private theorem five10588 : run (JointEval.check .five) 10588 4 = true := by decide +kernel
private theorem five10592 : run (JointEval.check .five) 10592 4 = true := by decide +kernel
private theorem five10596 : run (JointEval.check .five) 10596 4 = true := by decide +kernel
private theorem five10600 : run (JointEval.check .five) 10600 4 = true := by decide +kernel
private theorem five10604 : run (JointEval.check .five) 10604 4 = true := by decide +kernel
private theorem five10608 : run (JointEval.check .five) 10608 4 = true := by decide +kernel
private theorem five10612 : run (JointEval.check .five) 10612 4 = true := by decide +kernel
private theorem five10616 : run (JointEval.check .five) 10616 4 = true := by decide +kernel
private theorem five10620 : run (JointEval.check .five) 10620 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 10496 10624 := (join (join (join (join (join (sound five10496) (sound five10500)) (join (sound five10504) (sound five10508))) (join (join (sound five10512) (sound five10516)) (join (sound five10520) (sound five10524)))) (join (join (join (sound five10528) (sound five10532)) (join (sound five10536) (sound five10540))) (join (join (sound five10544) (sound five10548)) (join (sound five10552) (sound five10556))))) (join (join (join (join (sound five10560) (sound five10564)) (join (sound five10568) (sound five10572))) (join (join (sound five10576) (sound five10580)) (join (sound five10584) (sound five10588)))) (join (join (join (sound five10592) (sound five10596)) (join (sound five10600) (sound five10604))) (join (join (sound five10608) (sound five10612)) (join (sound five10616) (sound five10620))))))
end TuranK4Minus.JointShapeChecks7.B82
