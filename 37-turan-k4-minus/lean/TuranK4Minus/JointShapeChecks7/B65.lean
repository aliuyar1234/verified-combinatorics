import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B65
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five8320 : run (JointEval.check .five) 8320 4 = true := by decide +kernel
private theorem five8324 : run (JointEval.check .five) 8324 4 = true := by decide +kernel
private theorem five8328 : run (JointEval.check .five) 8328 4 = true := by decide +kernel
private theorem five8332 : run (JointEval.check .five) 8332 4 = true := by decide +kernel
private theorem five8336 : run (JointEval.check .five) 8336 4 = true := by decide +kernel
private theorem five8340 : run (JointEval.check .five) 8340 4 = true := by decide +kernel
private theorem five8344 : run (JointEval.check .five) 8344 4 = true := by decide +kernel
private theorem five8348 : run (JointEval.check .five) 8348 4 = true := by decide +kernel
private theorem five8352 : run (JointEval.check .five) 8352 4 = true := by decide +kernel
private theorem five8356 : run (JointEval.check .five) 8356 4 = true := by decide +kernel
private theorem five8360 : run (JointEval.check .five) 8360 4 = true := by decide +kernel
private theorem five8364 : run (JointEval.check .five) 8364 4 = true := by decide +kernel
private theorem five8368 : run (JointEval.check .five) 8368 4 = true := by decide +kernel
private theorem five8372 : run (JointEval.check .five) 8372 4 = true := by decide +kernel
private theorem five8376 : run (JointEval.check .five) 8376 4 = true := by decide +kernel
private theorem five8380 : run (JointEval.check .five) 8380 4 = true := by decide +kernel
private theorem five8384 : run (JointEval.check .five) 8384 4 = true := by decide +kernel
private theorem five8388 : run (JointEval.check .five) 8388 4 = true := by decide +kernel
private theorem five8392 : run (JointEval.check .five) 8392 4 = true := by decide +kernel
private theorem five8396 : run (JointEval.check .five) 8396 4 = true := by decide +kernel
private theorem five8400 : run (JointEval.check .five) 8400 4 = true := by decide +kernel
private theorem five8404 : run (JointEval.check .five) 8404 4 = true := by decide +kernel
private theorem five8408 : run (JointEval.check .five) 8408 4 = true := by decide +kernel
private theorem five8412 : run (JointEval.check .five) 8412 4 = true := by decide +kernel
private theorem five8416 : run (JointEval.check .five) 8416 4 = true := by decide +kernel
private theorem five8420 : run (JointEval.check .five) 8420 4 = true := by decide +kernel
private theorem five8424 : run (JointEval.check .five) 8424 4 = true := by decide +kernel
private theorem five8428 : run (JointEval.check .five) 8428 4 = true := by decide +kernel
private theorem five8432 : run (JointEval.check .five) 8432 4 = true := by decide +kernel
private theorem five8436 : run (JointEval.check .five) 8436 4 = true := by decide +kernel
private theorem five8440 : run (JointEval.check .five) 8440 4 = true := by decide +kernel
private theorem five8444 : run (JointEval.check .five) 8444 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 8320 8448 := (join (join (join (join (join (sound five8320) (sound five8324)) (join (sound five8328) (sound five8332))) (join (join (sound five8336) (sound five8340)) (join (sound five8344) (sound five8348)))) (join (join (join (sound five8352) (sound five8356)) (join (sound five8360) (sound five8364))) (join (join (sound five8368) (sound five8372)) (join (sound five8376) (sound five8380))))) (join (join (join (join (sound five8384) (sound five8388)) (join (sound five8392) (sound five8396))) (join (join (sound five8400) (sound five8404)) (join (sound five8408) (sound five8412)))) (join (join (join (sound five8416) (sound five8420)) (join (sound five8424) (sound five8428))) (join (join (sound five8432) (sound five8436)) (join (sound five8440) (sound five8444))))))
end TuranK4Minus.JointShapeChecks7.B65
