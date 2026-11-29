import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B58
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five7424 : run (JointEval.check .five) 7424 4 = true := by decide +kernel
private theorem five7428 : run (JointEval.check .five) 7428 4 = true := by decide +kernel
private theorem five7432 : run (JointEval.check .five) 7432 4 = true := by decide +kernel
private theorem five7436 : run (JointEval.check .five) 7436 4 = true := by decide +kernel
private theorem five7440 : run (JointEval.check .five) 7440 4 = true := by decide +kernel
private theorem five7444 : run (JointEval.check .five) 7444 4 = true := by decide +kernel
private theorem five7448 : run (JointEval.check .five) 7448 4 = true := by decide +kernel
private theorem five7452 : run (JointEval.check .five) 7452 4 = true := by decide +kernel
private theorem five7456 : run (JointEval.check .five) 7456 4 = true := by decide +kernel
private theorem five7460 : run (JointEval.check .five) 7460 4 = true := by decide +kernel
private theorem five7464 : run (JointEval.check .five) 7464 4 = true := by decide +kernel
private theorem five7468 : run (JointEval.check .five) 7468 4 = true := by decide +kernel
private theorem five7472 : run (JointEval.check .five) 7472 4 = true := by decide +kernel
private theorem five7476 : run (JointEval.check .five) 7476 4 = true := by decide +kernel
private theorem five7480 : run (JointEval.check .five) 7480 4 = true := by decide +kernel
private theorem five7484 : run (JointEval.check .five) 7484 4 = true := by decide +kernel
private theorem five7488 : run (JointEval.check .five) 7488 4 = true := by decide +kernel
private theorem five7492 : run (JointEval.check .five) 7492 4 = true := by decide +kernel
private theorem five7496 : run (JointEval.check .five) 7496 4 = true := by decide +kernel
private theorem five7500 : run (JointEval.check .five) 7500 4 = true := by decide +kernel
private theorem five7504 : run (JointEval.check .five) 7504 4 = true := by decide +kernel
private theorem five7508 : run (JointEval.check .five) 7508 4 = true := by decide +kernel
private theorem five7512 : run (JointEval.check .five) 7512 4 = true := by decide +kernel
private theorem five7516 : run (JointEval.check .five) 7516 4 = true := by decide +kernel
private theorem five7520 : run (JointEval.check .five) 7520 4 = true := by decide +kernel
private theorem five7524 : run (JointEval.check .five) 7524 4 = true := by decide +kernel
private theorem five7528 : run (JointEval.check .five) 7528 4 = true := by decide +kernel
private theorem five7532 : run (JointEval.check .five) 7532 4 = true := by decide +kernel
private theorem five7536 : run (JointEval.check .five) 7536 4 = true := by decide +kernel
private theorem five7540 : run (JointEval.check .five) 7540 4 = true := by decide +kernel
private theorem five7544 : run (JointEval.check .five) 7544 4 = true := by decide +kernel
private theorem five7548 : run (JointEval.check .five) 7548 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 7424 7552 := (join (join (join (join (join (sound five7424) (sound five7428)) (join (sound five7432) (sound five7436))) (join (join (sound five7440) (sound five7444)) (join (sound five7448) (sound five7452)))) (join (join (join (sound five7456) (sound five7460)) (join (sound five7464) (sound five7468))) (join (join (sound five7472) (sound five7476)) (join (sound five7480) (sound five7484))))) (join (join (join (join (sound five7488) (sound five7492)) (join (sound five7496) (sound five7500))) (join (join (sound five7504) (sound five7508)) (join (sound five7512) (sound five7516)))) (join (join (join (sound five7520) (sound five7524)) (join (sound five7528) (sound five7532))) (join (join (sound five7536) (sound five7540)) (join (sound five7544) (sound five7548))))))
end TuranK4Minus.JointShapeChecks7.B58
