import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B34
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five4352 : run (JointEval.check .five) 4352 4 = true := by decide +kernel
private theorem five4356 : run (JointEval.check .five) 4356 4 = true := by decide +kernel
private theorem five4360 : run (JointEval.check .five) 4360 4 = true := by decide +kernel
private theorem five4364 : run (JointEval.check .five) 4364 4 = true := by decide +kernel
private theorem five4368 : run (JointEval.check .five) 4368 4 = true := by decide +kernel
private theorem five4372 : run (JointEval.check .five) 4372 4 = true := by decide +kernel
private theorem five4376 : run (JointEval.check .five) 4376 4 = true := by decide +kernel
private theorem five4380 : run (JointEval.check .five) 4380 4 = true := by decide +kernel
private theorem five4384 : run (JointEval.check .five) 4384 4 = true := by decide +kernel
private theorem five4388 : run (JointEval.check .five) 4388 4 = true := by decide +kernel
private theorem five4392 : run (JointEval.check .five) 4392 4 = true := by decide +kernel
private theorem five4396 : run (JointEval.check .five) 4396 4 = true := by decide +kernel
private theorem five4400 : run (JointEval.check .five) 4400 4 = true := by decide +kernel
private theorem five4404 : run (JointEval.check .five) 4404 4 = true := by decide +kernel
private theorem five4408 : run (JointEval.check .five) 4408 4 = true := by decide +kernel
private theorem five4412 : run (JointEval.check .five) 4412 4 = true := by decide +kernel
private theorem five4416 : run (JointEval.check .five) 4416 4 = true := by decide +kernel
private theorem five4420 : run (JointEval.check .five) 4420 4 = true := by decide +kernel
private theorem five4424 : run (JointEval.check .five) 4424 4 = true := by decide +kernel
private theorem five4428 : run (JointEval.check .five) 4428 4 = true := by decide +kernel
private theorem five4432 : run (JointEval.check .five) 4432 4 = true := by decide +kernel
private theorem five4436 : run (JointEval.check .five) 4436 4 = true := by decide +kernel
private theorem five4440 : run (JointEval.check .five) 4440 4 = true := by decide +kernel
private theorem five4444 : run (JointEval.check .five) 4444 4 = true := by decide +kernel
private theorem five4448 : run (JointEval.check .five) 4448 4 = true := by decide +kernel
private theorem five4452 : run (JointEval.check .five) 4452 4 = true := by decide +kernel
private theorem five4456 : run (JointEval.check .five) 4456 4 = true := by decide +kernel
private theorem five4460 : run (JointEval.check .five) 4460 4 = true := by decide +kernel
private theorem five4464 : run (JointEval.check .five) 4464 4 = true := by decide +kernel
private theorem five4468 : run (JointEval.check .five) 4468 4 = true := by decide +kernel
private theorem five4472 : run (JointEval.check .five) 4472 4 = true := by decide +kernel
private theorem five4476 : run (JointEval.check .five) 4476 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 4352 4480 := (join (join (join (join (join (sound five4352) (sound five4356)) (join (sound five4360) (sound five4364))) (join (join (sound five4368) (sound five4372)) (join (sound five4376) (sound five4380)))) (join (join (join (sound five4384) (sound five4388)) (join (sound five4392) (sound five4396))) (join (join (sound five4400) (sound five4404)) (join (sound five4408) (sound five4412))))) (join (join (join (join (sound five4416) (sound five4420)) (join (sound five4424) (sound five4428))) (join (join (sound five4432) (sound five4436)) (join (sound five4440) (sound five4444)))) (join (join (join (sound five4448) (sound five4452)) (join (sound five4456) (sound five4460))) (join (join (sound five4464) (sound five4468)) (join (sound five4472) (sound five4476))))))
end TuranK4Minus.JointShapeChecks7.B34
