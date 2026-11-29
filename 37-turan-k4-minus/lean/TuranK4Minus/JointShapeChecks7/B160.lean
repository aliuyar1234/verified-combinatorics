import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B160
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five20480 : run (JointEval.check .five) 20480 4 = true := by decide +kernel
private theorem five20484 : run (JointEval.check .five) 20484 4 = true := by decide +kernel
private theorem five20488 : run (JointEval.check .five) 20488 4 = true := by decide +kernel
private theorem five20492 : run (JointEval.check .five) 20492 4 = true := by decide +kernel
private theorem five20496 : run (JointEval.check .five) 20496 4 = true := by decide +kernel
private theorem five20500 : run (JointEval.check .five) 20500 4 = true := by decide +kernel
private theorem five20504 : run (JointEval.check .five) 20504 4 = true := by decide +kernel
private theorem five20508 : run (JointEval.check .five) 20508 4 = true := by decide +kernel
private theorem five20512 : run (JointEval.check .five) 20512 4 = true := by decide +kernel
private theorem five20516 : run (JointEval.check .five) 20516 4 = true := by decide +kernel
private theorem five20520 : run (JointEval.check .five) 20520 4 = true := by decide +kernel
private theorem five20524 : run (JointEval.check .five) 20524 4 = true := by decide +kernel
private theorem five20528 : run (JointEval.check .five) 20528 4 = true := by decide +kernel
private theorem five20532 : run (JointEval.check .five) 20532 4 = true := by decide +kernel
private theorem five20536 : run (JointEval.check .five) 20536 4 = true := by decide +kernel
private theorem five20540 : run (JointEval.check .five) 20540 4 = true := by decide +kernel
private theorem five20544 : run (JointEval.check .five) 20544 4 = true := by decide +kernel
private theorem five20548 : run (JointEval.check .five) 20548 4 = true := by decide +kernel
private theorem five20552 : run (JointEval.check .five) 20552 4 = true := by decide +kernel
private theorem five20556 : run (JointEval.check .five) 20556 4 = true := by decide +kernel
private theorem five20560 : run (JointEval.check .five) 20560 4 = true := by decide +kernel
private theorem five20564 : run (JointEval.check .five) 20564 4 = true := by decide +kernel
private theorem five20568 : run (JointEval.check .five) 20568 4 = true := by decide +kernel
private theorem five20572 : run (JointEval.check .five) 20572 4 = true := by decide +kernel
private theorem five20576 : run (JointEval.check .five) 20576 4 = true := by decide +kernel
private theorem five20580 : run (JointEval.check .five) 20580 4 = true := by decide +kernel
private theorem five20584 : run (JointEval.check .five) 20584 4 = true := by decide +kernel
private theorem five20588 : run (JointEval.check .five) 20588 4 = true := by decide +kernel
private theorem five20592 : run (JointEval.check .five) 20592 4 = true := by decide +kernel
private theorem five20596 : run (JointEval.check .five) 20596 4 = true := by decide +kernel
private theorem five20600 : run (JointEval.check .five) 20600 4 = true := by decide +kernel
private theorem five20604 : run (JointEval.check .five) 20604 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 20480 20608 := (join (join (join (join (join (sound five20480) (sound five20484)) (join (sound five20488) (sound five20492))) (join (join (sound five20496) (sound five20500)) (join (sound five20504) (sound five20508)))) (join (join (join (sound five20512) (sound five20516)) (join (sound five20520) (sound five20524))) (join (join (sound five20528) (sound five20532)) (join (sound five20536) (sound five20540))))) (join (join (join (join (sound five20544) (sound five20548)) (join (sound five20552) (sound five20556))) (join (join (sound five20560) (sound five20564)) (join (sound five20568) (sound five20572)))) (join (join (join (sound five20576) (sound five20580)) (join (sound five20584) (sound five20588))) (join (join (sound five20592) (sound five20596)) (join (sound five20600) (sound five20604))))))
end TuranK4Minus.JointShapeChecks7.B160
