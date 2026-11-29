import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B120
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five15360 : run (JointEval.check .five) 15360 4 = true := by decide +kernel
private theorem five15364 : run (JointEval.check .five) 15364 4 = true := by decide +kernel
private theorem five15368 : run (JointEval.check .five) 15368 4 = true := by decide +kernel
private theorem five15372 : run (JointEval.check .five) 15372 4 = true := by decide +kernel
private theorem five15376 : run (JointEval.check .five) 15376 4 = true := by decide +kernel
private theorem five15380 : run (JointEval.check .five) 15380 4 = true := by decide +kernel
private theorem five15384 : run (JointEval.check .five) 15384 4 = true := by decide +kernel
private theorem five15388 : run (JointEval.check .five) 15388 4 = true := by decide +kernel
private theorem five15392 : run (JointEval.check .five) 15392 4 = true := by decide +kernel
private theorem five15396 : run (JointEval.check .five) 15396 4 = true := by decide +kernel
private theorem five15400 : run (JointEval.check .five) 15400 4 = true := by decide +kernel
private theorem five15404 : run (JointEval.check .five) 15404 4 = true := by decide +kernel
private theorem five15408 : run (JointEval.check .five) 15408 4 = true := by decide +kernel
private theorem five15412 : run (JointEval.check .five) 15412 4 = true := by decide +kernel
private theorem five15416 : run (JointEval.check .five) 15416 4 = true := by decide +kernel
private theorem five15420 : run (JointEval.check .five) 15420 4 = true := by decide +kernel
private theorem five15424 : run (JointEval.check .five) 15424 4 = true := by decide +kernel
private theorem five15428 : run (JointEval.check .five) 15428 4 = true := by decide +kernel
private theorem five15432 : run (JointEval.check .five) 15432 4 = true := by decide +kernel
private theorem five15436 : run (JointEval.check .five) 15436 4 = true := by decide +kernel
private theorem five15440 : run (JointEval.check .five) 15440 4 = true := by decide +kernel
private theorem five15444 : run (JointEval.check .five) 15444 4 = true := by decide +kernel
private theorem five15448 : run (JointEval.check .five) 15448 4 = true := by decide +kernel
private theorem five15452 : run (JointEval.check .five) 15452 4 = true := by decide +kernel
private theorem five15456 : run (JointEval.check .five) 15456 4 = true := by decide +kernel
private theorem five15460 : run (JointEval.check .five) 15460 4 = true := by decide +kernel
private theorem five15464 : run (JointEval.check .five) 15464 4 = true := by decide +kernel
private theorem five15468 : run (JointEval.check .five) 15468 4 = true := by decide +kernel
private theorem five15472 : run (JointEval.check .five) 15472 4 = true := by decide +kernel
private theorem five15476 : run (JointEval.check .five) 15476 4 = true := by decide +kernel
private theorem five15480 : run (JointEval.check .five) 15480 4 = true := by decide +kernel
private theorem five15484 : run (JointEval.check .five) 15484 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 15360 15488 := (join (join (join (join (join (sound five15360) (sound five15364)) (join (sound five15368) (sound five15372))) (join (join (sound five15376) (sound five15380)) (join (sound five15384) (sound five15388)))) (join (join (join (sound five15392) (sound five15396)) (join (sound five15400) (sound five15404))) (join (join (sound five15408) (sound five15412)) (join (sound five15416) (sound five15420))))) (join (join (join (join (sound five15424) (sound five15428)) (join (sound five15432) (sound five15436))) (join (join (sound five15440) (sound five15444)) (join (sound five15448) (sound five15452)))) (join (join (join (sound five15456) (sound five15460)) (join (sound five15464) (sound five15468))) (join (join (sound five15472) (sound five15476)) (join (sound five15480) (sound five15484))))))
end TuranK4Minus.JointShapeChecks7.B120
