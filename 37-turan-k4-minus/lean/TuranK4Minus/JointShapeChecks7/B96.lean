import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B96
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five12288 : run (JointEval.check .five) 12288 4 = true := by decide +kernel
private theorem five12292 : run (JointEval.check .five) 12292 4 = true := by decide +kernel
private theorem five12296 : run (JointEval.check .five) 12296 4 = true := by decide +kernel
private theorem five12300 : run (JointEval.check .five) 12300 4 = true := by decide +kernel
private theorem five12304 : run (JointEval.check .five) 12304 4 = true := by decide +kernel
private theorem five12308 : run (JointEval.check .five) 12308 4 = true := by decide +kernel
private theorem five12312 : run (JointEval.check .five) 12312 4 = true := by decide +kernel
private theorem five12316 : run (JointEval.check .five) 12316 4 = true := by decide +kernel
private theorem five12320 : run (JointEval.check .five) 12320 4 = true := by decide +kernel
private theorem five12324 : run (JointEval.check .five) 12324 4 = true := by decide +kernel
private theorem five12328 : run (JointEval.check .five) 12328 4 = true := by decide +kernel
private theorem five12332 : run (JointEval.check .five) 12332 4 = true := by decide +kernel
private theorem five12336 : run (JointEval.check .five) 12336 4 = true := by decide +kernel
private theorem five12340 : run (JointEval.check .five) 12340 4 = true := by decide +kernel
private theorem five12344 : run (JointEval.check .five) 12344 4 = true := by decide +kernel
private theorem five12348 : run (JointEval.check .five) 12348 4 = true := by decide +kernel
private theorem five12352 : run (JointEval.check .five) 12352 4 = true := by decide +kernel
private theorem five12356 : run (JointEval.check .five) 12356 4 = true := by decide +kernel
private theorem five12360 : run (JointEval.check .five) 12360 4 = true := by decide +kernel
private theorem five12364 : run (JointEval.check .five) 12364 4 = true := by decide +kernel
private theorem five12368 : run (JointEval.check .five) 12368 4 = true := by decide +kernel
private theorem five12372 : run (JointEval.check .five) 12372 4 = true := by decide +kernel
private theorem five12376 : run (JointEval.check .five) 12376 4 = true := by decide +kernel
private theorem five12380 : run (JointEval.check .five) 12380 4 = true := by decide +kernel
private theorem five12384 : run (JointEval.check .five) 12384 4 = true := by decide +kernel
private theorem five12388 : run (JointEval.check .five) 12388 4 = true := by decide +kernel
private theorem five12392 : run (JointEval.check .five) 12392 4 = true := by decide +kernel
private theorem five12396 : run (JointEval.check .five) 12396 4 = true := by decide +kernel
private theorem five12400 : run (JointEval.check .five) 12400 4 = true := by decide +kernel
private theorem five12404 : run (JointEval.check .five) 12404 4 = true := by decide +kernel
private theorem five12408 : run (JointEval.check .five) 12408 4 = true := by decide +kernel
private theorem five12412 : run (JointEval.check .five) 12412 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 12288 12416 := (join (join (join (join (join (sound five12288) (sound five12292)) (join (sound five12296) (sound five12300))) (join (join (sound five12304) (sound five12308)) (join (sound five12312) (sound five12316)))) (join (join (join (sound five12320) (sound five12324)) (join (sound five12328) (sound five12332))) (join (join (sound five12336) (sound five12340)) (join (sound five12344) (sound five12348))))) (join (join (join (join (sound five12352) (sound five12356)) (join (sound five12360) (sound five12364))) (join (join (sound five12368) (sound five12372)) (join (sound five12376) (sound five12380)))) (join (join (join (sound five12384) (sound five12388)) (join (sound five12392) (sound five12396))) (join (join (sound five12400) (sound five12404)) (join (sound five12408) (sound five12412))))))
end TuranK4Minus.JointShapeChecks7.B96
