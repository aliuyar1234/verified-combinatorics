import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B104
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five13312 : run (JointEval.check .five) 13312 4 = true := by decide +kernel
private theorem five13316 : run (JointEval.check .five) 13316 4 = true := by decide +kernel
private theorem five13320 : run (JointEval.check .five) 13320 4 = true := by decide +kernel
private theorem five13324 : run (JointEval.check .five) 13324 4 = true := by decide +kernel
private theorem five13328 : run (JointEval.check .five) 13328 4 = true := by decide +kernel
private theorem five13332 : run (JointEval.check .five) 13332 4 = true := by decide +kernel
private theorem five13336 : run (JointEval.check .five) 13336 4 = true := by decide +kernel
private theorem five13340 : run (JointEval.check .five) 13340 4 = true := by decide +kernel
private theorem five13344 : run (JointEval.check .five) 13344 4 = true := by decide +kernel
private theorem five13348 : run (JointEval.check .five) 13348 4 = true := by decide +kernel
private theorem five13352 : run (JointEval.check .five) 13352 4 = true := by decide +kernel
private theorem five13356 : run (JointEval.check .five) 13356 4 = true := by decide +kernel
private theorem five13360 : run (JointEval.check .five) 13360 4 = true := by decide +kernel
private theorem five13364 : run (JointEval.check .five) 13364 4 = true := by decide +kernel
private theorem five13368 : run (JointEval.check .five) 13368 4 = true := by decide +kernel
private theorem five13372 : run (JointEval.check .five) 13372 4 = true := by decide +kernel
private theorem five13376 : run (JointEval.check .five) 13376 4 = true := by decide +kernel
private theorem five13380 : run (JointEval.check .five) 13380 4 = true := by decide +kernel
private theorem five13384 : run (JointEval.check .five) 13384 4 = true := by decide +kernel
private theorem five13388 : run (JointEval.check .five) 13388 4 = true := by decide +kernel
private theorem five13392 : run (JointEval.check .five) 13392 4 = true := by decide +kernel
private theorem five13396 : run (JointEval.check .five) 13396 4 = true := by decide +kernel
private theorem five13400 : run (JointEval.check .five) 13400 4 = true := by decide +kernel
private theorem five13404 : run (JointEval.check .five) 13404 4 = true := by decide +kernel
private theorem five13408 : run (JointEval.check .five) 13408 4 = true := by decide +kernel
private theorem five13412 : run (JointEval.check .five) 13412 4 = true := by decide +kernel
private theorem five13416 : run (JointEval.check .five) 13416 4 = true := by decide +kernel
private theorem five13420 : run (JointEval.check .five) 13420 4 = true := by decide +kernel
private theorem five13424 : run (JointEval.check .five) 13424 4 = true := by decide +kernel
private theorem five13428 : run (JointEval.check .five) 13428 4 = true := by decide +kernel
private theorem five13432 : run (JointEval.check .five) 13432 4 = true := by decide +kernel
private theorem five13436 : run (JointEval.check .five) 13436 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 13312 13440 := (join (join (join (join (join (sound five13312) (sound five13316)) (join (sound five13320) (sound five13324))) (join (join (sound five13328) (sound five13332)) (join (sound five13336) (sound five13340)))) (join (join (join (sound five13344) (sound five13348)) (join (sound five13352) (sound five13356))) (join (join (sound five13360) (sound five13364)) (join (sound five13368) (sound five13372))))) (join (join (join (join (sound five13376) (sound five13380)) (join (sound five13384) (sound five13388))) (join (join (sound five13392) (sound five13396)) (join (sound five13400) (sound five13404)))) (join (join (join (sound five13408) (sound five13412)) (join (sound five13416) (sound five13420))) (join (join (sound five13424) (sound five13428)) (join (sound five13432) (sound five13436))))))
end TuranK4Minus.JointShapeChecks7.B104
