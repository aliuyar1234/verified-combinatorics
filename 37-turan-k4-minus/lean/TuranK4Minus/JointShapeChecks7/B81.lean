import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B81
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five10368 : run (JointEval.check .five) 10368 4 = true := by decide +kernel
private theorem five10372 : run (JointEval.check .five) 10372 4 = true := by decide +kernel
private theorem five10376 : run (JointEval.check .five) 10376 4 = true := by decide +kernel
private theorem five10380 : run (JointEval.check .five) 10380 4 = true := by decide +kernel
private theorem five10384 : run (JointEval.check .five) 10384 4 = true := by decide +kernel
private theorem five10388 : run (JointEval.check .five) 10388 4 = true := by decide +kernel
private theorem five10392 : run (JointEval.check .five) 10392 4 = true := by decide +kernel
private theorem five10396 : run (JointEval.check .five) 10396 4 = true := by decide +kernel
private theorem five10400 : run (JointEval.check .five) 10400 4 = true := by decide +kernel
private theorem five10404 : run (JointEval.check .five) 10404 4 = true := by decide +kernel
private theorem five10408 : run (JointEval.check .five) 10408 4 = true := by decide +kernel
private theorem five10412 : run (JointEval.check .five) 10412 4 = true := by decide +kernel
private theorem five10416 : run (JointEval.check .five) 10416 4 = true := by decide +kernel
private theorem five10420 : run (JointEval.check .five) 10420 4 = true := by decide +kernel
private theorem five10424 : run (JointEval.check .five) 10424 4 = true := by decide +kernel
private theorem five10428 : run (JointEval.check .five) 10428 4 = true := by decide +kernel
private theorem five10432 : run (JointEval.check .five) 10432 4 = true := by decide +kernel
private theorem five10436 : run (JointEval.check .five) 10436 4 = true := by decide +kernel
private theorem five10440 : run (JointEval.check .five) 10440 4 = true := by decide +kernel
private theorem five10444 : run (JointEval.check .five) 10444 4 = true := by decide +kernel
private theorem five10448 : run (JointEval.check .five) 10448 4 = true := by decide +kernel
private theorem five10452 : run (JointEval.check .five) 10452 4 = true := by decide +kernel
private theorem five10456 : run (JointEval.check .five) 10456 4 = true := by decide +kernel
private theorem five10460 : run (JointEval.check .five) 10460 4 = true := by decide +kernel
private theorem five10464 : run (JointEval.check .five) 10464 4 = true := by decide +kernel
private theorem five10468 : run (JointEval.check .five) 10468 4 = true := by decide +kernel
private theorem five10472 : run (JointEval.check .five) 10472 4 = true := by decide +kernel
private theorem five10476 : run (JointEval.check .five) 10476 4 = true := by decide +kernel
private theorem five10480 : run (JointEval.check .five) 10480 4 = true := by decide +kernel
private theorem five10484 : run (JointEval.check .five) 10484 4 = true := by decide +kernel
private theorem five10488 : run (JointEval.check .five) 10488 4 = true := by decide +kernel
private theorem five10492 : run (JointEval.check .five) 10492 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 10368 10496 := (join (join (join (join (join (sound five10368) (sound five10372)) (join (sound five10376) (sound five10380))) (join (join (sound five10384) (sound five10388)) (join (sound five10392) (sound five10396)))) (join (join (join (sound five10400) (sound five10404)) (join (sound five10408) (sound five10412))) (join (join (sound five10416) (sound five10420)) (join (sound five10424) (sound five10428))))) (join (join (join (join (sound five10432) (sound five10436)) (join (sound five10440) (sound five10444))) (join (join (sound five10448) (sound five10452)) (join (sound five10456) (sound five10460)))) (join (join (join (sound five10464) (sound five10468)) (join (sound five10472) (sound five10476))) (join (join (sound five10480) (sound five10484)) (join (sound five10488) (sound five10492))))))
end TuranK4Minus.JointShapeChecks7.B81
