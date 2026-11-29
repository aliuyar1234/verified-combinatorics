import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B35
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five4480 : run (JointEval.check .five) 4480 4 = true := by decide +kernel
private theorem five4484 : run (JointEval.check .five) 4484 4 = true := by decide +kernel
private theorem five4488 : run (JointEval.check .five) 4488 4 = true := by decide +kernel
private theorem five4492 : run (JointEval.check .five) 4492 4 = true := by decide +kernel
private theorem five4496 : run (JointEval.check .five) 4496 4 = true := by decide +kernel
private theorem five4500 : run (JointEval.check .five) 4500 4 = true := by decide +kernel
private theorem five4504 : run (JointEval.check .five) 4504 4 = true := by decide +kernel
private theorem five4508 : run (JointEval.check .five) 4508 4 = true := by decide +kernel
private theorem five4512 : run (JointEval.check .five) 4512 4 = true := by decide +kernel
private theorem five4516 : run (JointEval.check .five) 4516 4 = true := by decide +kernel
private theorem five4520 : run (JointEval.check .five) 4520 4 = true := by decide +kernel
private theorem five4524 : run (JointEval.check .five) 4524 4 = true := by decide +kernel
private theorem five4528 : run (JointEval.check .five) 4528 4 = true := by decide +kernel
private theorem five4532 : run (JointEval.check .five) 4532 4 = true := by decide +kernel
private theorem five4536 : run (JointEval.check .five) 4536 4 = true := by decide +kernel
private theorem five4540 : run (JointEval.check .five) 4540 4 = true := by decide +kernel
private theorem five4544 : run (JointEval.check .five) 4544 4 = true := by decide +kernel
private theorem five4548 : run (JointEval.check .five) 4548 4 = true := by decide +kernel
private theorem five4552 : run (JointEval.check .five) 4552 4 = true := by decide +kernel
private theorem five4556 : run (JointEval.check .five) 4556 4 = true := by decide +kernel
private theorem five4560 : run (JointEval.check .five) 4560 4 = true := by decide +kernel
private theorem five4564 : run (JointEval.check .five) 4564 4 = true := by decide +kernel
private theorem five4568 : run (JointEval.check .five) 4568 4 = true := by decide +kernel
private theorem five4572 : run (JointEval.check .five) 4572 4 = true := by decide +kernel
private theorem five4576 : run (JointEval.check .five) 4576 4 = true := by decide +kernel
private theorem five4580 : run (JointEval.check .five) 4580 4 = true := by decide +kernel
private theorem five4584 : run (JointEval.check .five) 4584 4 = true := by decide +kernel
private theorem five4588 : run (JointEval.check .five) 4588 4 = true := by decide +kernel
private theorem five4592 : run (JointEval.check .five) 4592 4 = true := by decide +kernel
private theorem five4596 : run (JointEval.check .five) 4596 4 = true := by decide +kernel
private theorem five4600 : run (JointEval.check .five) 4600 4 = true := by decide +kernel
private theorem five4604 : run (JointEval.check .five) 4604 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 4480 4608 := (join (join (join (join (join (sound five4480) (sound five4484)) (join (sound five4488) (sound five4492))) (join (join (sound five4496) (sound five4500)) (join (sound five4504) (sound five4508)))) (join (join (join (sound five4512) (sound five4516)) (join (sound five4520) (sound five4524))) (join (join (sound five4528) (sound five4532)) (join (sound five4536) (sound five4540))))) (join (join (join (join (sound five4544) (sound five4548)) (join (sound five4552) (sound five4556))) (join (join (sound five4560) (sound five4564)) (join (sound five4568) (sound five4572)))) (join (join (join (sound five4576) (sound five4580)) (join (sound five4584) (sound five4588))) (join (join (sound five4592) (sound five4596)) (join (sound five4600) (sound five4604))))))
end TuranK4Minus.JointShapeChecks7.B35
