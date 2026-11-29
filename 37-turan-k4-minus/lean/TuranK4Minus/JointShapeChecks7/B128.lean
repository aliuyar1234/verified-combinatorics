import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B128
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five16384 : run (JointEval.check .five) 16384 4 = true := by decide +kernel
private theorem five16388 : run (JointEval.check .five) 16388 4 = true := by decide +kernel
private theorem five16392 : run (JointEval.check .five) 16392 4 = true := by decide +kernel
private theorem five16396 : run (JointEval.check .five) 16396 4 = true := by decide +kernel
private theorem five16400 : run (JointEval.check .five) 16400 4 = true := by decide +kernel
private theorem five16404 : run (JointEval.check .five) 16404 4 = true := by decide +kernel
private theorem five16408 : run (JointEval.check .five) 16408 4 = true := by decide +kernel
private theorem five16412 : run (JointEval.check .five) 16412 4 = true := by decide +kernel
private theorem five16416 : run (JointEval.check .five) 16416 4 = true := by decide +kernel
private theorem five16420 : run (JointEval.check .five) 16420 4 = true := by decide +kernel
private theorem five16424 : run (JointEval.check .five) 16424 4 = true := by decide +kernel
private theorem five16428 : run (JointEval.check .five) 16428 4 = true := by decide +kernel
private theorem five16432 : run (JointEval.check .five) 16432 4 = true := by decide +kernel
private theorem five16436 : run (JointEval.check .five) 16436 4 = true := by decide +kernel
private theorem five16440 : run (JointEval.check .five) 16440 4 = true := by decide +kernel
private theorem five16444 : run (JointEval.check .five) 16444 4 = true := by decide +kernel
private theorem five16448 : run (JointEval.check .five) 16448 4 = true := by decide +kernel
private theorem five16452 : run (JointEval.check .five) 16452 4 = true := by decide +kernel
private theorem five16456 : run (JointEval.check .five) 16456 4 = true := by decide +kernel
private theorem five16460 : run (JointEval.check .five) 16460 4 = true := by decide +kernel
private theorem five16464 : run (JointEval.check .five) 16464 4 = true := by decide +kernel
private theorem five16468 : run (JointEval.check .five) 16468 4 = true := by decide +kernel
private theorem five16472 : run (JointEval.check .five) 16472 4 = true := by decide +kernel
private theorem five16476 : run (JointEval.check .five) 16476 4 = true := by decide +kernel
private theorem five16480 : run (JointEval.check .five) 16480 4 = true := by decide +kernel
private theorem five16484 : run (JointEval.check .five) 16484 4 = true := by decide +kernel
private theorem five16488 : run (JointEval.check .five) 16488 4 = true := by decide +kernel
private theorem five16492 : run (JointEval.check .five) 16492 4 = true := by decide +kernel
private theorem five16496 : run (JointEval.check .five) 16496 4 = true := by decide +kernel
private theorem five16500 : run (JointEval.check .five) 16500 4 = true := by decide +kernel
private theorem five16504 : run (JointEval.check .five) 16504 4 = true := by decide +kernel
private theorem five16508 : run (JointEval.check .five) 16508 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 16384 16512 := (join (join (join (join (join (sound five16384) (sound five16388)) (join (sound five16392) (sound five16396))) (join (join (sound five16400) (sound five16404)) (join (sound five16408) (sound five16412)))) (join (join (join (sound five16416) (sound five16420)) (join (sound five16424) (sound five16428))) (join (join (sound five16432) (sound five16436)) (join (sound five16440) (sound five16444))))) (join (join (join (join (sound five16448) (sound five16452)) (join (sound five16456) (sound five16460))) (join (join (sound five16464) (sound five16468)) (join (sound five16472) (sound five16476)))) (join (join (join (sound five16480) (sound five16484)) (join (sound five16488) (sound five16492))) (join (join (sound five16496) (sound five16500)) (join (sound five16504) (sound five16508))))))
end TuranK4Minus.JointShapeChecks7.B128
