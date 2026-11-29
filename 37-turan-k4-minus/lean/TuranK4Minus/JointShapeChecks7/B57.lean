import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B57
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five7296 : run (JointEval.check .five) 7296 4 = true := by decide +kernel
private theorem five7300 : run (JointEval.check .five) 7300 4 = true := by decide +kernel
private theorem five7304 : run (JointEval.check .five) 7304 4 = true := by decide +kernel
private theorem five7308 : run (JointEval.check .five) 7308 4 = true := by decide +kernel
private theorem five7312 : run (JointEval.check .five) 7312 4 = true := by decide +kernel
private theorem five7316 : run (JointEval.check .five) 7316 4 = true := by decide +kernel
private theorem five7320 : run (JointEval.check .five) 7320 4 = true := by decide +kernel
private theorem five7324 : run (JointEval.check .five) 7324 4 = true := by decide +kernel
private theorem five7328 : run (JointEval.check .five) 7328 4 = true := by decide +kernel
private theorem five7332 : run (JointEval.check .five) 7332 4 = true := by decide +kernel
private theorem five7336 : run (JointEval.check .five) 7336 4 = true := by decide +kernel
private theorem five7340 : run (JointEval.check .five) 7340 4 = true := by decide +kernel
private theorem five7344 : run (JointEval.check .five) 7344 4 = true := by decide +kernel
private theorem five7348 : run (JointEval.check .five) 7348 4 = true := by decide +kernel
private theorem five7352 : run (JointEval.check .five) 7352 4 = true := by decide +kernel
private theorem five7356 : run (JointEval.check .five) 7356 4 = true := by decide +kernel
private theorem five7360 : run (JointEval.check .five) 7360 4 = true := by decide +kernel
private theorem five7364 : run (JointEval.check .five) 7364 4 = true := by decide +kernel
private theorem five7368 : run (JointEval.check .five) 7368 4 = true := by decide +kernel
private theorem five7372 : run (JointEval.check .five) 7372 4 = true := by decide +kernel
private theorem five7376 : run (JointEval.check .five) 7376 4 = true := by decide +kernel
private theorem five7380 : run (JointEval.check .five) 7380 4 = true := by decide +kernel
private theorem five7384 : run (JointEval.check .five) 7384 4 = true := by decide +kernel
private theorem five7388 : run (JointEval.check .five) 7388 4 = true := by decide +kernel
private theorem five7392 : run (JointEval.check .five) 7392 4 = true := by decide +kernel
private theorem five7396 : run (JointEval.check .five) 7396 4 = true := by decide +kernel
private theorem five7400 : run (JointEval.check .five) 7400 4 = true := by decide +kernel
private theorem five7404 : run (JointEval.check .five) 7404 4 = true := by decide +kernel
private theorem five7408 : run (JointEval.check .five) 7408 4 = true := by decide +kernel
private theorem five7412 : run (JointEval.check .five) 7412 4 = true := by decide +kernel
private theorem five7416 : run (JointEval.check .five) 7416 4 = true := by decide +kernel
private theorem five7420 : run (JointEval.check .five) 7420 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 7296 7424 := (join (join (join (join (join (sound five7296) (sound five7300)) (join (sound five7304) (sound five7308))) (join (join (sound five7312) (sound five7316)) (join (sound five7320) (sound five7324)))) (join (join (join (sound five7328) (sound five7332)) (join (sound five7336) (sound five7340))) (join (join (sound five7344) (sound five7348)) (join (sound five7352) (sound five7356))))) (join (join (join (join (sound five7360) (sound five7364)) (join (sound five7368) (sound five7372))) (join (join (sound five7376) (sound five7380)) (join (sound five7384) (sound five7388)))) (join (join (join (sound five7392) (sound five7396)) (join (sound five7400) (sound five7404))) (join (join (sound five7408) (sound five7412)) (join (sound five7416) (sound five7420))))))
end TuranK4Minus.JointShapeChecks7.B57
