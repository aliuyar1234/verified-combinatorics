import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B27
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five3456 : run (JointEval.check .five) 3456 4 = true := by decide +kernel
private theorem five3460 : run (JointEval.check .five) 3460 4 = true := by decide +kernel
private theorem five3464 : run (JointEval.check .five) 3464 4 = true := by decide +kernel
private theorem five3468 : run (JointEval.check .five) 3468 4 = true := by decide +kernel
private theorem five3472 : run (JointEval.check .five) 3472 4 = true := by decide +kernel
private theorem five3476 : run (JointEval.check .five) 3476 4 = true := by decide +kernel
private theorem five3480 : run (JointEval.check .five) 3480 4 = true := by decide +kernel
private theorem five3484 : run (JointEval.check .five) 3484 4 = true := by decide +kernel
private theorem five3488 : run (JointEval.check .five) 3488 4 = true := by decide +kernel
private theorem five3492 : run (JointEval.check .five) 3492 4 = true := by decide +kernel
private theorem five3496 : run (JointEval.check .five) 3496 4 = true := by decide +kernel
private theorem five3500 : run (JointEval.check .five) 3500 4 = true := by decide +kernel
private theorem five3504 : run (JointEval.check .five) 3504 4 = true := by decide +kernel
private theorem five3508 : run (JointEval.check .five) 3508 4 = true := by decide +kernel
private theorem five3512 : run (JointEval.check .five) 3512 4 = true := by decide +kernel
private theorem five3516 : run (JointEval.check .five) 3516 4 = true := by decide +kernel
private theorem five3520 : run (JointEval.check .five) 3520 4 = true := by decide +kernel
private theorem five3524 : run (JointEval.check .five) 3524 4 = true := by decide +kernel
private theorem five3528 : run (JointEval.check .five) 3528 4 = true := by decide +kernel
private theorem five3532 : run (JointEval.check .five) 3532 4 = true := by decide +kernel
private theorem five3536 : run (JointEval.check .five) 3536 4 = true := by decide +kernel
private theorem five3540 : run (JointEval.check .five) 3540 4 = true := by decide +kernel
private theorem five3544 : run (JointEval.check .five) 3544 4 = true := by decide +kernel
private theorem five3548 : run (JointEval.check .five) 3548 4 = true := by decide +kernel
private theorem five3552 : run (JointEval.check .five) 3552 4 = true := by decide +kernel
private theorem five3556 : run (JointEval.check .five) 3556 4 = true := by decide +kernel
private theorem five3560 : run (JointEval.check .five) 3560 4 = true := by decide +kernel
private theorem five3564 : run (JointEval.check .five) 3564 4 = true := by decide +kernel
private theorem five3568 : run (JointEval.check .five) 3568 4 = true := by decide +kernel
private theorem five3572 : run (JointEval.check .five) 3572 4 = true := by decide +kernel
private theorem five3576 : run (JointEval.check .five) 3576 4 = true := by decide +kernel
private theorem five3580 : run (JointEval.check .five) 3580 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 3456 3584 := (join (join (join (join (join (sound five3456) (sound five3460)) (join (sound five3464) (sound five3468))) (join (join (sound five3472) (sound five3476)) (join (sound five3480) (sound five3484)))) (join (join (join (sound five3488) (sound five3492)) (join (sound five3496) (sound five3500))) (join (join (sound five3504) (sound five3508)) (join (sound five3512) (sound five3516))))) (join (join (join (join (sound five3520) (sound five3524)) (join (sound five3528) (sound five3532))) (join (join (sound five3536) (sound five3540)) (join (sound five3544) (sound five3548)))) (join (join (join (sound five3552) (sound five3556)) (join (sound five3560) (sound five3564))) (join (join (sound five3568) (sound five3572)) (join (sound five3576) (sound five3580))))))
end TuranK4Minus.JointShapeChecks7.B27
