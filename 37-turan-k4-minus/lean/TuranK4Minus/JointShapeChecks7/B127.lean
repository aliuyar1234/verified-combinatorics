import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B127
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five16256 : run (JointEval.check .five) 16256 4 = true := by decide +kernel
private theorem five16260 : run (JointEval.check .five) 16260 4 = true := by decide +kernel
private theorem five16264 : run (JointEval.check .five) 16264 4 = true := by decide +kernel
private theorem five16268 : run (JointEval.check .five) 16268 4 = true := by decide +kernel
private theorem five16272 : run (JointEval.check .five) 16272 4 = true := by decide +kernel
private theorem five16276 : run (JointEval.check .five) 16276 4 = true := by decide +kernel
private theorem five16280 : run (JointEval.check .five) 16280 4 = true := by decide +kernel
private theorem five16284 : run (JointEval.check .five) 16284 4 = true := by decide +kernel
private theorem five16288 : run (JointEval.check .five) 16288 4 = true := by decide +kernel
private theorem five16292 : run (JointEval.check .five) 16292 4 = true := by decide +kernel
private theorem five16296 : run (JointEval.check .five) 16296 4 = true := by decide +kernel
private theorem five16300 : run (JointEval.check .five) 16300 4 = true := by decide +kernel
private theorem five16304 : run (JointEval.check .five) 16304 4 = true := by decide +kernel
private theorem five16308 : run (JointEval.check .five) 16308 4 = true := by decide +kernel
private theorem five16312 : run (JointEval.check .five) 16312 4 = true := by decide +kernel
private theorem five16316 : run (JointEval.check .five) 16316 4 = true := by decide +kernel
private theorem five16320 : run (JointEval.check .five) 16320 4 = true := by decide +kernel
private theorem five16324 : run (JointEval.check .five) 16324 4 = true := by decide +kernel
private theorem five16328 : run (JointEval.check .five) 16328 4 = true := by decide +kernel
private theorem five16332 : run (JointEval.check .five) 16332 4 = true := by decide +kernel
private theorem five16336 : run (JointEval.check .five) 16336 4 = true := by decide +kernel
private theorem five16340 : run (JointEval.check .five) 16340 4 = true := by decide +kernel
private theorem five16344 : run (JointEval.check .five) 16344 4 = true := by decide +kernel
private theorem five16348 : run (JointEval.check .five) 16348 4 = true := by decide +kernel
private theorem five16352 : run (JointEval.check .five) 16352 4 = true := by decide +kernel
private theorem five16356 : run (JointEval.check .five) 16356 4 = true := by decide +kernel
private theorem five16360 : run (JointEval.check .five) 16360 4 = true := by decide +kernel
private theorem five16364 : run (JointEval.check .five) 16364 4 = true := by decide +kernel
private theorem five16368 : run (JointEval.check .five) 16368 4 = true := by decide +kernel
private theorem five16372 : run (JointEval.check .five) 16372 4 = true := by decide +kernel
private theorem five16376 : run (JointEval.check .five) 16376 4 = true := by decide +kernel
private theorem five16380 : run (JointEval.check .five) 16380 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 16256 16384 := (join (join (join (join (join (sound five16256) (sound five16260)) (join (sound five16264) (sound five16268))) (join (join (sound five16272) (sound five16276)) (join (sound five16280) (sound five16284)))) (join (join (join (sound five16288) (sound five16292)) (join (sound five16296) (sound five16300))) (join (join (sound five16304) (sound five16308)) (join (sound five16312) (sound five16316))))) (join (join (join (join (sound five16320) (sound five16324)) (join (sound five16328) (sound five16332))) (join (join (sound five16336) (sound five16340)) (join (sound five16344) (sound five16348)))) (join (join (join (sound five16352) (sound five16356)) (join (sound five16360) (sound five16364))) (join (join (sound five16368) (sound five16372)) (join (sound five16376) (sound five16380))))))
end TuranK4Minus.JointShapeChecks7.B127
