import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B113
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five14464 : run (JointEval.check .five) 14464 4 = true := by decide +kernel
private theorem five14468 : run (JointEval.check .five) 14468 4 = true := by decide +kernel
private theorem five14472 : run (JointEval.check .five) 14472 4 = true := by decide +kernel
private theorem five14476 : run (JointEval.check .five) 14476 4 = true := by decide +kernel
private theorem five14480 : run (JointEval.check .five) 14480 4 = true := by decide +kernel
private theorem five14484 : run (JointEval.check .five) 14484 4 = true := by decide +kernel
private theorem five14488 : run (JointEval.check .five) 14488 4 = true := by decide +kernel
private theorem five14492 : run (JointEval.check .five) 14492 4 = true := by decide +kernel
private theorem five14496 : run (JointEval.check .five) 14496 4 = true := by decide +kernel
private theorem five14500 : run (JointEval.check .five) 14500 4 = true := by decide +kernel
private theorem five14504 : run (JointEval.check .five) 14504 4 = true := by decide +kernel
private theorem five14508 : run (JointEval.check .five) 14508 4 = true := by decide +kernel
private theorem five14512 : run (JointEval.check .five) 14512 4 = true := by decide +kernel
private theorem five14516 : run (JointEval.check .five) 14516 4 = true := by decide +kernel
private theorem five14520 : run (JointEval.check .five) 14520 4 = true := by decide +kernel
private theorem five14524 : run (JointEval.check .five) 14524 4 = true := by decide +kernel
private theorem five14528 : run (JointEval.check .five) 14528 4 = true := by decide +kernel
private theorem five14532 : run (JointEval.check .five) 14532 4 = true := by decide +kernel
private theorem five14536 : run (JointEval.check .five) 14536 4 = true := by decide +kernel
private theorem five14540 : run (JointEval.check .five) 14540 4 = true := by decide +kernel
private theorem five14544 : run (JointEval.check .five) 14544 4 = true := by decide +kernel
private theorem five14548 : run (JointEval.check .five) 14548 4 = true := by decide +kernel
private theorem five14552 : run (JointEval.check .five) 14552 4 = true := by decide +kernel
private theorem five14556 : run (JointEval.check .five) 14556 4 = true := by decide +kernel
private theorem five14560 : run (JointEval.check .five) 14560 4 = true := by decide +kernel
private theorem five14564 : run (JointEval.check .five) 14564 4 = true := by decide +kernel
private theorem five14568 : run (JointEval.check .five) 14568 4 = true := by decide +kernel
private theorem five14572 : run (JointEval.check .five) 14572 4 = true := by decide +kernel
private theorem five14576 : run (JointEval.check .five) 14576 4 = true := by decide +kernel
private theorem five14580 : run (JointEval.check .five) 14580 4 = true := by decide +kernel
private theorem five14584 : run (JointEval.check .five) 14584 4 = true := by decide +kernel
private theorem five14588 : run (JointEval.check .five) 14588 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 14464 14592 := (join (join (join (join (join (sound five14464) (sound five14468)) (join (sound five14472) (sound five14476))) (join (join (sound five14480) (sound five14484)) (join (sound five14488) (sound five14492)))) (join (join (join (sound five14496) (sound five14500)) (join (sound five14504) (sound five14508))) (join (join (sound five14512) (sound five14516)) (join (sound five14520) (sound five14524))))) (join (join (join (join (sound five14528) (sound five14532)) (join (sound five14536) (sound five14540))) (join (join (sound five14544) (sound five14548)) (join (sound five14552) (sound five14556)))) (join (join (join (sound five14560) (sound five14564)) (join (sound five14568) (sound five14572))) (join (join (sound five14576) (sound five14580)) (join (sound five14584) (sound five14588))))))
end TuranK4Minus.JointShapeChecks7.B113
