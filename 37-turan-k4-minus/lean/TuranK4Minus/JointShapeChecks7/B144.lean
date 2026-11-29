import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B144
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five18432 : run (JointEval.check .five) 18432 4 = true := by decide +kernel
private theorem five18436 : run (JointEval.check .five) 18436 4 = true := by decide +kernel
private theorem five18440 : run (JointEval.check .five) 18440 4 = true := by decide +kernel
private theorem five18444 : run (JointEval.check .five) 18444 4 = true := by decide +kernel
private theorem five18448 : run (JointEval.check .five) 18448 4 = true := by decide +kernel
private theorem five18452 : run (JointEval.check .five) 18452 4 = true := by decide +kernel
private theorem five18456 : run (JointEval.check .five) 18456 4 = true := by decide +kernel
private theorem five18460 : run (JointEval.check .five) 18460 4 = true := by decide +kernel
private theorem five18464 : run (JointEval.check .five) 18464 4 = true := by decide +kernel
private theorem five18468 : run (JointEval.check .five) 18468 4 = true := by decide +kernel
private theorem five18472 : run (JointEval.check .five) 18472 4 = true := by decide +kernel
private theorem five18476 : run (JointEval.check .five) 18476 4 = true := by decide +kernel
private theorem five18480 : run (JointEval.check .five) 18480 4 = true := by decide +kernel
private theorem five18484 : run (JointEval.check .five) 18484 4 = true := by decide +kernel
private theorem five18488 : run (JointEval.check .five) 18488 4 = true := by decide +kernel
private theorem five18492 : run (JointEval.check .five) 18492 4 = true := by decide +kernel
private theorem five18496 : run (JointEval.check .five) 18496 4 = true := by decide +kernel
private theorem five18500 : run (JointEval.check .five) 18500 4 = true := by decide +kernel
private theorem five18504 : run (JointEval.check .five) 18504 4 = true := by decide +kernel
private theorem five18508 : run (JointEval.check .five) 18508 4 = true := by decide +kernel
private theorem five18512 : run (JointEval.check .five) 18512 4 = true := by decide +kernel
private theorem five18516 : run (JointEval.check .five) 18516 4 = true := by decide +kernel
private theorem five18520 : run (JointEval.check .five) 18520 4 = true := by decide +kernel
private theorem five18524 : run (JointEval.check .five) 18524 4 = true := by decide +kernel
private theorem five18528 : run (JointEval.check .five) 18528 4 = true := by decide +kernel
private theorem five18532 : run (JointEval.check .five) 18532 4 = true := by decide +kernel
private theorem five18536 : run (JointEval.check .five) 18536 4 = true := by decide +kernel
private theorem five18540 : run (JointEval.check .five) 18540 4 = true := by decide +kernel
private theorem five18544 : run (JointEval.check .five) 18544 4 = true := by decide +kernel
private theorem five18548 : run (JointEval.check .five) 18548 4 = true := by decide +kernel
private theorem five18552 : run (JointEval.check .five) 18552 4 = true := by decide +kernel
private theorem five18556 : run (JointEval.check .five) 18556 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 18432 18560 := (join (join (join (join (join (sound five18432) (sound five18436)) (join (sound five18440) (sound five18444))) (join (join (sound five18448) (sound five18452)) (join (sound five18456) (sound five18460)))) (join (join (join (sound five18464) (sound five18468)) (join (sound five18472) (sound five18476))) (join (join (sound five18480) (sound five18484)) (join (sound five18488) (sound five18492))))) (join (join (join (join (sound five18496) (sound five18500)) (join (sound five18504) (sound five18508))) (join (join (sound five18512) (sound five18516)) (join (sound five18520) (sound five18524)))) (join (join (join (sound five18528) (sound five18532)) (join (sound five18536) (sound five18540))) (join (join (sound five18544) (sound five18548)) (join (sound five18552) (sound five18556))))))
end TuranK4Minus.JointShapeChecks7.B144
