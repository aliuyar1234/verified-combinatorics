import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B143
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five18304 : run (JointEval.check .five) 18304 4 = true := by decide +kernel
private theorem five18308 : run (JointEval.check .five) 18308 4 = true := by decide +kernel
private theorem five18312 : run (JointEval.check .five) 18312 4 = true := by decide +kernel
private theorem five18316 : run (JointEval.check .five) 18316 4 = true := by decide +kernel
private theorem five18320 : run (JointEval.check .five) 18320 4 = true := by decide +kernel
private theorem five18324 : run (JointEval.check .five) 18324 4 = true := by decide +kernel
private theorem five18328 : run (JointEval.check .five) 18328 4 = true := by decide +kernel
private theorem five18332 : run (JointEval.check .five) 18332 4 = true := by decide +kernel
private theorem five18336 : run (JointEval.check .five) 18336 4 = true := by decide +kernel
private theorem five18340 : run (JointEval.check .five) 18340 4 = true := by decide +kernel
private theorem five18344 : run (JointEval.check .five) 18344 4 = true := by decide +kernel
private theorem five18348 : run (JointEval.check .five) 18348 4 = true := by decide +kernel
private theorem five18352 : run (JointEval.check .five) 18352 4 = true := by decide +kernel
private theorem five18356 : run (JointEval.check .five) 18356 4 = true := by decide +kernel
private theorem five18360 : run (JointEval.check .five) 18360 4 = true := by decide +kernel
private theorem five18364 : run (JointEval.check .five) 18364 4 = true := by decide +kernel
private theorem five18368 : run (JointEval.check .five) 18368 4 = true := by decide +kernel
private theorem five18372 : run (JointEval.check .five) 18372 4 = true := by decide +kernel
private theorem five18376 : run (JointEval.check .five) 18376 4 = true := by decide +kernel
private theorem five18380 : run (JointEval.check .five) 18380 4 = true := by decide +kernel
private theorem five18384 : run (JointEval.check .five) 18384 4 = true := by decide +kernel
private theorem five18388 : run (JointEval.check .five) 18388 4 = true := by decide +kernel
private theorem five18392 : run (JointEval.check .five) 18392 4 = true := by decide +kernel
private theorem five18396 : run (JointEval.check .five) 18396 4 = true := by decide +kernel
private theorem five18400 : run (JointEval.check .five) 18400 4 = true := by decide +kernel
private theorem five18404 : run (JointEval.check .five) 18404 4 = true := by decide +kernel
private theorem five18408 : run (JointEval.check .five) 18408 4 = true := by decide +kernel
private theorem five18412 : run (JointEval.check .five) 18412 4 = true := by decide +kernel
private theorem five18416 : run (JointEval.check .five) 18416 4 = true := by decide +kernel
private theorem five18420 : run (JointEval.check .five) 18420 4 = true := by decide +kernel
private theorem five18424 : run (JointEval.check .five) 18424 4 = true := by decide +kernel
private theorem five18428 : run (JointEval.check .five) 18428 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 18304 18432 := (join (join (join (join (join (sound five18304) (sound five18308)) (join (sound five18312) (sound five18316))) (join (join (sound five18320) (sound five18324)) (join (sound five18328) (sound five18332)))) (join (join (join (sound five18336) (sound five18340)) (join (sound five18344) (sound five18348))) (join (join (sound five18352) (sound five18356)) (join (sound five18360) (sound five18364))))) (join (join (join (join (sound five18368) (sound five18372)) (join (sound five18376) (sound five18380))) (join (join (sound five18384) (sound five18388)) (join (sound five18392) (sound five18396)))) (join (join (join (sound five18400) (sound five18404)) (join (sound five18408) (sound five18412))) (join (join (sound five18416) (sound five18420)) (join (sound five18424) (sound five18428))))))
end TuranK4Minus.JointShapeChecks7.B143
