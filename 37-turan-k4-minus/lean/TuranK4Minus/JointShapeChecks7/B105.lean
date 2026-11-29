import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B105
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five13440 : run (JointEval.check .five) 13440 4 = true := by decide +kernel
private theorem five13444 : run (JointEval.check .five) 13444 4 = true := by decide +kernel
private theorem five13448 : run (JointEval.check .five) 13448 4 = true := by decide +kernel
private theorem five13452 : run (JointEval.check .five) 13452 4 = true := by decide +kernel
private theorem five13456 : run (JointEval.check .five) 13456 4 = true := by decide +kernel
private theorem five13460 : run (JointEval.check .five) 13460 4 = true := by decide +kernel
private theorem five13464 : run (JointEval.check .five) 13464 4 = true := by decide +kernel
private theorem five13468 : run (JointEval.check .five) 13468 4 = true := by decide +kernel
private theorem five13472 : run (JointEval.check .five) 13472 4 = true := by decide +kernel
private theorem five13476 : run (JointEval.check .five) 13476 4 = true := by decide +kernel
private theorem five13480 : run (JointEval.check .five) 13480 4 = true := by decide +kernel
private theorem five13484 : run (JointEval.check .five) 13484 4 = true := by decide +kernel
private theorem five13488 : run (JointEval.check .five) 13488 4 = true := by decide +kernel
private theorem five13492 : run (JointEval.check .five) 13492 4 = true := by decide +kernel
private theorem five13496 : run (JointEval.check .five) 13496 4 = true := by decide +kernel
private theorem five13500 : run (JointEval.check .five) 13500 4 = true := by decide +kernel
private theorem five13504 : run (JointEval.check .five) 13504 4 = true := by decide +kernel
private theorem five13508 : run (JointEval.check .five) 13508 4 = true := by decide +kernel
private theorem five13512 : run (JointEval.check .five) 13512 4 = true := by decide +kernel
private theorem five13516 : run (JointEval.check .five) 13516 4 = true := by decide +kernel
private theorem five13520 : run (JointEval.check .five) 13520 4 = true := by decide +kernel
private theorem five13524 : run (JointEval.check .five) 13524 4 = true := by decide +kernel
private theorem five13528 : run (JointEval.check .five) 13528 4 = true := by decide +kernel
private theorem five13532 : run (JointEval.check .five) 13532 4 = true := by decide +kernel
private theorem five13536 : run (JointEval.check .five) 13536 4 = true := by decide +kernel
private theorem five13540 : run (JointEval.check .five) 13540 4 = true := by decide +kernel
private theorem five13544 : run (JointEval.check .five) 13544 4 = true := by decide +kernel
private theorem five13548 : run (JointEval.check .five) 13548 4 = true := by decide +kernel
private theorem five13552 : run (JointEval.check .five) 13552 4 = true := by decide +kernel
private theorem five13556 : run (JointEval.check .five) 13556 4 = true := by decide +kernel
private theorem five13560 : run (JointEval.check .five) 13560 4 = true := by decide +kernel
private theorem five13564 : run (JointEval.check .five) 13564 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 13440 13568 := (join (join (join (join (join (sound five13440) (sound five13444)) (join (sound five13448) (sound five13452))) (join (join (sound five13456) (sound five13460)) (join (sound five13464) (sound five13468)))) (join (join (join (sound five13472) (sound five13476)) (join (sound five13480) (sound five13484))) (join (join (sound five13488) (sound five13492)) (join (sound five13496) (sound five13500))))) (join (join (join (join (sound five13504) (sound five13508)) (join (sound five13512) (sound five13516))) (join (join (sound five13520) (sound five13524)) (join (sound five13528) (sound five13532)))) (join (join (join (sound five13536) (sound five13540)) (join (sound five13544) (sound five13548))) (join (join (sound five13552) (sound five13556)) (join (sound five13560) (sound five13564))))))
end TuranK4Minus.JointShapeChecks7.B105
