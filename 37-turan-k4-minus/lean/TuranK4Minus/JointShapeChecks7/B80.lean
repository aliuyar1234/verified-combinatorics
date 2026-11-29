import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B80
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five10240 : run (JointEval.check .five) 10240 4 = true := by decide +kernel
private theorem five10244 : run (JointEval.check .five) 10244 4 = true := by decide +kernel
private theorem five10248 : run (JointEval.check .five) 10248 4 = true := by decide +kernel
private theorem five10252 : run (JointEval.check .five) 10252 4 = true := by decide +kernel
private theorem five10256 : run (JointEval.check .five) 10256 4 = true := by decide +kernel
private theorem five10260 : run (JointEval.check .five) 10260 4 = true := by decide +kernel
private theorem five10264 : run (JointEval.check .five) 10264 4 = true := by decide +kernel
private theorem five10268 : run (JointEval.check .five) 10268 4 = true := by decide +kernel
private theorem five10272 : run (JointEval.check .five) 10272 4 = true := by decide +kernel
private theorem five10276 : run (JointEval.check .five) 10276 4 = true := by decide +kernel
private theorem five10280 : run (JointEval.check .five) 10280 4 = true := by decide +kernel
private theorem five10284 : run (JointEval.check .five) 10284 4 = true := by decide +kernel
private theorem five10288 : run (JointEval.check .five) 10288 4 = true := by decide +kernel
private theorem five10292 : run (JointEval.check .five) 10292 4 = true := by decide +kernel
private theorem five10296 : run (JointEval.check .five) 10296 4 = true := by decide +kernel
private theorem five10300 : run (JointEval.check .five) 10300 4 = true := by decide +kernel
private theorem five10304 : run (JointEval.check .five) 10304 4 = true := by decide +kernel
private theorem five10308 : run (JointEval.check .five) 10308 4 = true := by decide +kernel
private theorem five10312 : run (JointEval.check .five) 10312 4 = true := by decide +kernel
private theorem five10316 : run (JointEval.check .five) 10316 4 = true := by decide +kernel
private theorem five10320 : run (JointEval.check .five) 10320 4 = true := by decide +kernel
private theorem five10324 : run (JointEval.check .five) 10324 4 = true := by decide +kernel
private theorem five10328 : run (JointEval.check .five) 10328 4 = true := by decide +kernel
private theorem five10332 : run (JointEval.check .five) 10332 4 = true := by decide +kernel
private theorem five10336 : run (JointEval.check .five) 10336 4 = true := by decide +kernel
private theorem five10340 : run (JointEval.check .five) 10340 4 = true := by decide +kernel
private theorem five10344 : run (JointEval.check .five) 10344 4 = true := by decide +kernel
private theorem five10348 : run (JointEval.check .five) 10348 4 = true := by decide +kernel
private theorem five10352 : run (JointEval.check .five) 10352 4 = true := by decide +kernel
private theorem five10356 : run (JointEval.check .five) 10356 4 = true := by decide +kernel
private theorem five10360 : run (JointEval.check .five) 10360 4 = true := by decide +kernel
private theorem five10364 : run (JointEval.check .five) 10364 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 10240 10368 := (join (join (join (join (join (sound five10240) (sound five10244)) (join (sound five10248) (sound five10252))) (join (join (sound five10256) (sound five10260)) (join (sound five10264) (sound five10268)))) (join (join (join (sound five10272) (sound five10276)) (join (sound five10280) (sound five10284))) (join (join (sound five10288) (sound five10292)) (join (sound five10296) (sound five10300))))) (join (join (join (join (sound five10304) (sound five10308)) (join (sound five10312) (sound five10316))) (join (join (sound five10320) (sound five10324)) (join (sound five10328) (sound five10332)))) (join (join (join (sound five10336) (sound five10340)) (join (sound five10344) (sound five10348))) (join (join (sound five10352) (sound five10356)) (join (sound five10360) (sound five10364))))))
end TuranK4Minus.JointShapeChecks7.B80
