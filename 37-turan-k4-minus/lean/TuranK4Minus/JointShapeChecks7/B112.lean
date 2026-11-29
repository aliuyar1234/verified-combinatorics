import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B112
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five14336 : run (JointEval.check .five) 14336 4 = true := by decide +kernel
private theorem five14340 : run (JointEval.check .five) 14340 4 = true := by decide +kernel
private theorem five14344 : run (JointEval.check .five) 14344 4 = true := by decide +kernel
private theorem five14348 : run (JointEval.check .five) 14348 4 = true := by decide +kernel
private theorem five14352 : run (JointEval.check .five) 14352 4 = true := by decide +kernel
private theorem five14356 : run (JointEval.check .five) 14356 4 = true := by decide +kernel
private theorem five14360 : run (JointEval.check .five) 14360 4 = true := by decide +kernel
private theorem five14364 : run (JointEval.check .five) 14364 4 = true := by decide +kernel
private theorem five14368 : run (JointEval.check .five) 14368 4 = true := by decide +kernel
private theorem five14372 : run (JointEval.check .five) 14372 4 = true := by decide +kernel
private theorem five14376 : run (JointEval.check .five) 14376 4 = true := by decide +kernel
private theorem five14380 : run (JointEval.check .five) 14380 4 = true := by decide +kernel
private theorem five14384 : run (JointEval.check .five) 14384 4 = true := by decide +kernel
private theorem five14388 : run (JointEval.check .five) 14388 4 = true := by decide +kernel
private theorem five14392 : run (JointEval.check .five) 14392 4 = true := by decide +kernel
private theorem five14396 : run (JointEval.check .five) 14396 4 = true := by decide +kernel
private theorem five14400 : run (JointEval.check .five) 14400 4 = true := by decide +kernel
private theorem five14404 : run (JointEval.check .five) 14404 4 = true := by decide +kernel
private theorem five14408 : run (JointEval.check .five) 14408 4 = true := by decide +kernel
private theorem five14412 : run (JointEval.check .five) 14412 4 = true := by decide +kernel
private theorem five14416 : run (JointEval.check .five) 14416 4 = true := by decide +kernel
private theorem five14420 : run (JointEval.check .five) 14420 4 = true := by decide +kernel
private theorem five14424 : run (JointEval.check .five) 14424 4 = true := by decide +kernel
private theorem five14428 : run (JointEval.check .five) 14428 4 = true := by decide +kernel
private theorem five14432 : run (JointEval.check .five) 14432 4 = true := by decide +kernel
private theorem five14436 : run (JointEval.check .five) 14436 4 = true := by decide +kernel
private theorem five14440 : run (JointEval.check .five) 14440 4 = true := by decide +kernel
private theorem five14444 : run (JointEval.check .five) 14444 4 = true := by decide +kernel
private theorem five14448 : run (JointEval.check .five) 14448 4 = true := by decide +kernel
private theorem five14452 : run (JointEval.check .five) 14452 4 = true := by decide +kernel
private theorem five14456 : run (JointEval.check .five) 14456 4 = true := by decide +kernel
private theorem five14460 : run (JointEval.check .five) 14460 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 14336 14464 := (join (join (join (join (join (sound five14336) (sound five14340)) (join (sound five14344) (sound five14348))) (join (join (sound five14352) (sound five14356)) (join (sound five14360) (sound five14364)))) (join (join (join (sound five14368) (sound five14372)) (join (sound five14376) (sound five14380))) (join (join (sound five14384) (sound five14388)) (join (sound five14392) (sound five14396))))) (join (join (join (join (sound five14400) (sound five14404)) (join (sound five14408) (sound five14412))) (join (join (sound five14416) (sound five14420)) (join (sound five14424) (sound five14428)))) (join (join (join (sound five14432) (sound five14436)) (join (sound five14440) (sound five14444))) (join (join (sound five14448) (sound five14452)) (join (sound five14456) (sound five14460))))))
end TuranK4Minus.JointShapeChecks7.B112
