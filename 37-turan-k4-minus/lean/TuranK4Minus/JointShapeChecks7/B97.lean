import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B97
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five12416 : run (JointEval.check .five) 12416 4 = true := by decide +kernel
private theorem five12420 : run (JointEval.check .five) 12420 4 = true := by decide +kernel
private theorem five12424 : run (JointEval.check .five) 12424 4 = true := by decide +kernel
private theorem five12428 : run (JointEval.check .five) 12428 4 = true := by decide +kernel
private theorem five12432 : run (JointEval.check .five) 12432 4 = true := by decide +kernel
private theorem five12436 : run (JointEval.check .five) 12436 4 = true := by decide +kernel
private theorem five12440 : run (JointEval.check .five) 12440 4 = true := by decide +kernel
private theorem five12444 : run (JointEval.check .five) 12444 4 = true := by decide +kernel
private theorem five12448 : run (JointEval.check .five) 12448 4 = true := by decide +kernel
private theorem five12452 : run (JointEval.check .five) 12452 4 = true := by decide +kernel
private theorem five12456 : run (JointEval.check .five) 12456 4 = true := by decide +kernel
private theorem five12460 : run (JointEval.check .five) 12460 4 = true := by decide +kernel
private theorem five12464 : run (JointEval.check .five) 12464 4 = true := by decide +kernel
private theorem five12468 : run (JointEval.check .five) 12468 4 = true := by decide +kernel
private theorem five12472 : run (JointEval.check .five) 12472 4 = true := by decide +kernel
private theorem five12476 : run (JointEval.check .five) 12476 4 = true := by decide +kernel
private theorem five12480 : run (JointEval.check .five) 12480 4 = true := by decide +kernel
private theorem five12484 : run (JointEval.check .five) 12484 4 = true := by decide +kernel
private theorem five12488 : run (JointEval.check .five) 12488 4 = true := by decide +kernel
private theorem five12492 : run (JointEval.check .five) 12492 4 = true := by decide +kernel
private theorem five12496 : run (JointEval.check .five) 12496 4 = true := by decide +kernel
private theorem five12500 : run (JointEval.check .five) 12500 4 = true := by decide +kernel
private theorem five12504 : run (JointEval.check .five) 12504 4 = true := by decide +kernel
private theorem five12508 : run (JointEval.check .five) 12508 4 = true := by decide +kernel
private theorem five12512 : run (JointEval.check .five) 12512 4 = true := by decide +kernel
private theorem five12516 : run (JointEval.check .five) 12516 4 = true := by decide +kernel
private theorem five12520 : run (JointEval.check .five) 12520 4 = true := by decide +kernel
private theorem five12524 : run (JointEval.check .five) 12524 4 = true := by decide +kernel
private theorem five12528 : run (JointEval.check .five) 12528 4 = true := by decide +kernel
private theorem five12532 : run (JointEval.check .five) 12532 4 = true := by decide +kernel
private theorem five12536 : run (JointEval.check .five) 12536 4 = true := by decide +kernel
private theorem five12540 : run (JointEval.check .five) 12540 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 12416 12544 := (join (join (join (join (join (sound five12416) (sound five12420)) (join (sound five12424) (sound five12428))) (join (join (sound five12432) (sound five12436)) (join (sound five12440) (sound five12444)))) (join (join (join (sound five12448) (sound five12452)) (join (sound five12456) (sound five12460))) (join (join (sound five12464) (sound five12468)) (join (sound five12472) (sound five12476))))) (join (join (join (join (sound five12480) (sound five12484)) (join (sound five12488) (sound five12492))) (join (join (sound five12496) (sound five12500)) (join (sound five12504) (sound five12508)))) (join (join (join (sound five12512) (sound five12516)) (join (sound five12520) (sound five12524))) (join (join (sound five12528) (sound five12532)) (join (sound five12536) (sound five12540))))))
end TuranK4Minus.JointShapeChecks7.B97
