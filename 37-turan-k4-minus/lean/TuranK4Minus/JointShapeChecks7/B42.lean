import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B42
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five5376 : run (JointEval.check .five) 5376 4 = true := by decide +kernel
private theorem five5380 : run (JointEval.check .five) 5380 4 = true := by decide +kernel
private theorem five5384 : run (JointEval.check .five) 5384 4 = true := by decide +kernel
private theorem five5388 : run (JointEval.check .five) 5388 4 = true := by decide +kernel
private theorem five5392 : run (JointEval.check .five) 5392 4 = true := by decide +kernel
private theorem five5396 : run (JointEval.check .five) 5396 4 = true := by decide +kernel
private theorem five5400 : run (JointEval.check .five) 5400 4 = true := by decide +kernel
private theorem five5404 : run (JointEval.check .five) 5404 4 = true := by decide +kernel
private theorem five5408 : run (JointEval.check .five) 5408 4 = true := by decide +kernel
private theorem five5412 : run (JointEval.check .five) 5412 4 = true := by decide +kernel
private theorem five5416 : run (JointEval.check .five) 5416 4 = true := by decide +kernel
private theorem five5420 : run (JointEval.check .five) 5420 4 = true := by decide +kernel
private theorem five5424 : run (JointEval.check .five) 5424 4 = true := by decide +kernel
private theorem five5428 : run (JointEval.check .five) 5428 4 = true := by decide +kernel
private theorem five5432 : run (JointEval.check .five) 5432 4 = true := by decide +kernel
private theorem five5436 : run (JointEval.check .five) 5436 4 = true := by decide +kernel
private theorem five5440 : run (JointEval.check .five) 5440 4 = true := by decide +kernel
private theorem five5444 : run (JointEval.check .five) 5444 4 = true := by decide +kernel
private theorem five5448 : run (JointEval.check .five) 5448 4 = true := by decide +kernel
private theorem five5452 : run (JointEval.check .five) 5452 4 = true := by decide +kernel
private theorem five5456 : run (JointEval.check .five) 5456 4 = true := by decide +kernel
private theorem five5460 : run (JointEval.check .five) 5460 4 = true := by decide +kernel
private theorem five5464 : run (JointEval.check .five) 5464 4 = true := by decide +kernel
private theorem five5468 : run (JointEval.check .five) 5468 4 = true := by decide +kernel
private theorem five5472 : run (JointEval.check .five) 5472 4 = true := by decide +kernel
private theorem five5476 : run (JointEval.check .five) 5476 4 = true := by decide +kernel
private theorem five5480 : run (JointEval.check .five) 5480 4 = true := by decide +kernel
private theorem five5484 : run (JointEval.check .five) 5484 4 = true := by decide +kernel
private theorem five5488 : run (JointEval.check .five) 5488 4 = true := by decide +kernel
private theorem five5492 : run (JointEval.check .five) 5492 4 = true := by decide +kernel
private theorem five5496 : run (JointEval.check .five) 5496 4 = true := by decide +kernel
private theorem five5500 : run (JointEval.check .five) 5500 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 5376 5504 := (join (join (join (join (join (sound five5376) (sound five5380)) (join (sound five5384) (sound five5388))) (join (join (sound five5392) (sound five5396)) (join (sound five5400) (sound five5404)))) (join (join (join (sound five5408) (sound five5412)) (join (sound five5416) (sound five5420))) (join (join (sound five5424) (sound five5428)) (join (sound five5432) (sound five5436))))) (join (join (join (join (sound five5440) (sound five5444)) (join (sound five5448) (sound five5452))) (join (join (sound five5456) (sound five5460)) (join (sound five5464) (sound five5468)))) (join (join (join (sound five5472) (sound five5476)) (join (sound five5480) (sound five5484))) (join (join (sound five5488) (sound five5492)) (join (sound five5496) (sound five5500))))))
end TuranK4Minus.JointShapeChecks7.B42
