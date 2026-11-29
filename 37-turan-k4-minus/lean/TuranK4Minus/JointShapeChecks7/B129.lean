import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B129
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five16512 : run (JointEval.check .five) 16512 4 = true := by decide +kernel
private theorem five16516 : run (JointEval.check .five) 16516 4 = true := by decide +kernel
private theorem five16520 : run (JointEval.check .five) 16520 4 = true := by decide +kernel
private theorem five16524 : run (JointEval.check .five) 16524 4 = true := by decide +kernel
private theorem five16528 : run (JointEval.check .five) 16528 4 = true := by decide +kernel
private theorem five16532 : run (JointEval.check .five) 16532 4 = true := by decide +kernel
private theorem five16536 : run (JointEval.check .five) 16536 4 = true := by decide +kernel
private theorem five16540 : run (JointEval.check .five) 16540 4 = true := by decide +kernel
private theorem five16544 : run (JointEval.check .five) 16544 4 = true := by decide +kernel
private theorem five16548 : run (JointEval.check .five) 16548 4 = true := by decide +kernel
private theorem five16552 : run (JointEval.check .five) 16552 4 = true := by decide +kernel
private theorem five16556 : run (JointEval.check .five) 16556 4 = true := by decide +kernel
private theorem five16560 : run (JointEval.check .five) 16560 4 = true := by decide +kernel
private theorem five16564 : run (JointEval.check .five) 16564 4 = true := by decide +kernel
private theorem five16568 : run (JointEval.check .five) 16568 4 = true := by decide +kernel
private theorem five16572 : run (JointEval.check .five) 16572 4 = true := by decide +kernel
private theorem five16576 : run (JointEval.check .five) 16576 4 = true := by decide +kernel
private theorem five16580 : run (JointEval.check .five) 16580 4 = true := by decide +kernel
private theorem five16584 : run (JointEval.check .five) 16584 4 = true := by decide +kernel
private theorem five16588 : run (JointEval.check .five) 16588 4 = true := by decide +kernel
private theorem five16592 : run (JointEval.check .five) 16592 4 = true := by decide +kernel
private theorem five16596 : run (JointEval.check .five) 16596 4 = true := by decide +kernel
private theorem five16600 : run (JointEval.check .five) 16600 4 = true := by decide +kernel
private theorem five16604 : run (JointEval.check .five) 16604 4 = true := by decide +kernel
private theorem five16608 : run (JointEval.check .five) 16608 4 = true := by decide +kernel
private theorem five16612 : run (JointEval.check .five) 16612 4 = true := by decide +kernel
private theorem five16616 : run (JointEval.check .five) 16616 4 = true := by decide +kernel
private theorem five16620 : run (JointEval.check .five) 16620 4 = true := by decide +kernel
private theorem five16624 : run (JointEval.check .five) 16624 4 = true := by decide +kernel
private theorem five16628 : run (JointEval.check .five) 16628 4 = true := by decide +kernel
private theorem five16632 : run (JointEval.check .five) 16632 4 = true := by decide +kernel
private theorem five16636 : run (JointEval.check .five) 16636 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 16512 16640 := (join (join (join (join (join (sound five16512) (sound five16516)) (join (sound five16520) (sound five16524))) (join (join (sound five16528) (sound five16532)) (join (sound five16536) (sound five16540)))) (join (join (join (sound five16544) (sound five16548)) (join (sound five16552) (sound five16556))) (join (join (sound five16560) (sound five16564)) (join (sound five16568) (sound five16572))))) (join (join (join (join (sound five16576) (sound five16580)) (join (sound five16584) (sound five16588))) (join (join (sound five16592) (sound five16596)) (join (sound five16600) (sound five16604)))) (join (join (join (sound five16608) (sound five16612)) (join (sound five16616) (sound five16620))) (join (join (sound five16624) (sound five16628)) (join (sound five16632) (sound five16636))))))
end TuranK4Minus.JointShapeChecks7.B129
