import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B136
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five17408 : run (JointEval.check .five) 17408 4 = true := by decide +kernel
private theorem five17412 : run (JointEval.check .five) 17412 4 = true := by decide +kernel
private theorem five17416 : run (JointEval.check .five) 17416 4 = true := by decide +kernel
private theorem five17420 : run (JointEval.check .five) 17420 4 = true := by decide +kernel
private theorem five17424 : run (JointEval.check .five) 17424 4 = true := by decide +kernel
private theorem five17428 : run (JointEval.check .five) 17428 4 = true := by decide +kernel
private theorem five17432 : run (JointEval.check .five) 17432 4 = true := by decide +kernel
private theorem five17436 : run (JointEval.check .five) 17436 4 = true := by decide +kernel
private theorem five17440 : run (JointEval.check .five) 17440 4 = true := by decide +kernel
private theorem five17444 : run (JointEval.check .five) 17444 4 = true := by decide +kernel
private theorem five17448 : run (JointEval.check .five) 17448 4 = true := by decide +kernel
private theorem five17452 : run (JointEval.check .five) 17452 4 = true := by decide +kernel
private theorem five17456 : run (JointEval.check .five) 17456 4 = true := by decide +kernel
private theorem five17460 : run (JointEval.check .five) 17460 4 = true := by decide +kernel
private theorem five17464 : run (JointEval.check .five) 17464 4 = true := by decide +kernel
private theorem five17468 : run (JointEval.check .five) 17468 4 = true := by decide +kernel
private theorem five17472 : run (JointEval.check .five) 17472 4 = true := by decide +kernel
private theorem five17476 : run (JointEval.check .five) 17476 4 = true := by decide +kernel
private theorem five17480 : run (JointEval.check .five) 17480 4 = true := by decide +kernel
private theorem five17484 : run (JointEval.check .five) 17484 4 = true := by decide +kernel
private theorem five17488 : run (JointEval.check .five) 17488 4 = true := by decide +kernel
private theorem five17492 : run (JointEval.check .five) 17492 4 = true := by decide +kernel
private theorem five17496 : run (JointEval.check .five) 17496 4 = true := by decide +kernel
private theorem five17500 : run (JointEval.check .five) 17500 4 = true := by decide +kernel
private theorem five17504 : run (JointEval.check .five) 17504 4 = true := by decide +kernel
private theorem five17508 : run (JointEval.check .five) 17508 4 = true := by decide +kernel
private theorem five17512 : run (JointEval.check .five) 17512 4 = true := by decide +kernel
private theorem five17516 : run (JointEval.check .five) 17516 4 = true := by decide +kernel
private theorem five17520 : run (JointEval.check .five) 17520 4 = true := by decide +kernel
private theorem five17524 : run (JointEval.check .five) 17524 4 = true := by decide +kernel
private theorem five17528 : run (JointEval.check .five) 17528 4 = true := by decide +kernel
private theorem five17532 : run (JointEval.check .five) 17532 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 17408 17536 := (join (join (join (join (join (sound five17408) (sound five17412)) (join (sound five17416) (sound five17420))) (join (join (sound five17424) (sound five17428)) (join (sound five17432) (sound five17436)))) (join (join (join (sound five17440) (sound five17444)) (join (sound five17448) (sound five17452))) (join (join (sound five17456) (sound five17460)) (join (sound five17464) (sound five17468))))) (join (join (join (join (sound five17472) (sound five17476)) (join (sound five17480) (sound five17484))) (join (join (sound five17488) (sound five17492)) (join (sound five17496) (sound five17500)))) (join (join (join (sound five17504) (sound five17508)) (join (sound five17512) (sound five17516))) (join (join (sound five17520) (sound five17524)) (join (sound five17528) (sound five17532))))))
end TuranK4Minus.JointShapeChecks7.B136
