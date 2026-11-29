import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B66
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five8448 : run (JointEval.check .five) 8448 4 = true := by decide +kernel
private theorem five8452 : run (JointEval.check .five) 8452 4 = true := by decide +kernel
private theorem five8456 : run (JointEval.check .five) 8456 4 = true := by decide +kernel
private theorem five8460 : run (JointEval.check .five) 8460 4 = true := by decide +kernel
private theorem five8464 : run (JointEval.check .five) 8464 4 = true := by decide +kernel
private theorem five8468 : run (JointEval.check .five) 8468 4 = true := by decide +kernel
private theorem five8472 : run (JointEval.check .five) 8472 4 = true := by decide +kernel
private theorem five8476 : run (JointEval.check .five) 8476 4 = true := by decide +kernel
private theorem five8480 : run (JointEval.check .five) 8480 4 = true := by decide +kernel
private theorem five8484 : run (JointEval.check .five) 8484 4 = true := by decide +kernel
private theorem five8488 : run (JointEval.check .five) 8488 4 = true := by decide +kernel
private theorem five8492 : run (JointEval.check .five) 8492 4 = true := by decide +kernel
private theorem five8496 : run (JointEval.check .five) 8496 4 = true := by decide +kernel
private theorem five8500 : run (JointEval.check .five) 8500 4 = true := by decide +kernel
private theorem five8504 : run (JointEval.check .five) 8504 4 = true := by decide +kernel
private theorem five8508 : run (JointEval.check .five) 8508 4 = true := by decide +kernel
private theorem five8512 : run (JointEval.check .five) 8512 4 = true := by decide +kernel
private theorem five8516 : run (JointEval.check .five) 8516 4 = true := by decide +kernel
private theorem five8520 : run (JointEval.check .five) 8520 4 = true := by decide +kernel
private theorem five8524 : run (JointEval.check .five) 8524 4 = true := by decide +kernel
private theorem five8528 : run (JointEval.check .five) 8528 4 = true := by decide +kernel
private theorem five8532 : run (JointEval.check .five) 8532 4 = true := by decide +kernel
private theorem five8536 : run (JointEval.check .five) 8536 4 = true := by decide +kernel
private theorem five8540 : run (JointEval.check .five) 8540 4 = true := by decide +kernel
private theorem five8544 : run (JointEval.check .five) 8544 4 = true := by decide +kernel
private theorem five8548 : run (JointEval.check .five) 8548 4 = true := by decide +kernel
private theorem five8552 : run (JointEval.check .five) 8552 4 = true := by decide +kernel
private theorem five8556 : run (JointEval.check .five) 8556 4 = true := by decide +kernel
private theorem five8560 : run (JointEval.check .five) 8560 4 = true := by decide +kernel
private theorem five8564 : run (JointEval.check .five) 8564 4 = true := by decide +kernel
private theorem five8568 : run (JointEval.check .five) 8568 4 = true := by decide +kernel
private theorem five8572 : run (JointEval.check .five) 8572 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 8448 8576 := (join (join (join (join (join (sound five8448) (sound five8452)) (join (sound five8456) (sound five8460))) (join (join (sound five8464) (sound five8468)) (join (sound five8472) (sound five8476)))) (join (join (join (sound five8480) (sound five8484)) (join (sound five8488) (sound five8492))) (join (join (sound five8496) (sound five8500)) (join (sound five8504) (sound five8508))))) (join (join (join (join (sound five8512) (sound five8516)) (join (sound five8520) (sound five8524))) (join (join (sound five8528) (sound five8532)) (join (sound five8536) (sound five8540)))) (join (join (join (sound five8544) (sound five8548)) (join (sound five8552) (sound five8556))) (join (join (sound five8560) (sound five8564)) (join (sound five8568) (sound five8572))))))
end TuranK4Minus.JointShapeChecks7.B66
