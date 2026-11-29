import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B135
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five17280 : run (JointEval.check .five) 17280 4 = true := by decide +kernel
private theorem five17284 : run (JointEval.check .five) 17284 4 = true := by decide +kernel
private theorem five17288 : run (JointEval.check .five) 17288 4 = true := by decide +kernel
private theorem five17292 : run (JointEval.check .five) 17292 4 = true := by decide +kernel
private theorem five17296 : run (JointEval.check .five) 17296 4 = true := by decide +kernel
private theorem five17300 : run (JointEval.check .five) 17300 4 = true := by decide +kernel
private theorem five17304 : run (JointEval.check .five) 17304 4 = true := by decide +kernel
private theorem five17308 : run (JointEval.check .five) 17308 4 = true := by decide +kernel
private theorem five17312 : run (JointEval.check .five) 17312 4 = true := by decide +kernel
private theorem five17316 : run (JointEval.check .five) 17316 4 = true := by decide +kernel
private theorem five17320 : run (JointEval.check .five) 17320 4 = true := by decide +kernel
private theorem five17324 : run (JointEval.check .five) 17324 4 = true := by decide +kernel
private theorem five17328 : run (JointEval.check .five) 17328 4 = true := by decide +kernel
private theorem five17332 : run (JointEval.check .five) 17332 4 = true := by decide +kernel
private theorem five17336 : run (JointEval.check .five) 17336 4 = true := by decide +kernel
private theorem five17340 : run (JointEval.check .five) 17340 4 = true := by decide +kernel
private theorem five17344 : run (JointEval.check .five) 17344 4 = true := by decide +kernel
private theorem five17348 : run (JointEval.check .five) 17348 4 = true := by decide +kernel
private theorem five17352 : run (JointEval.check .five) 17352 4 = true := by decide +kernel
private theorem five17356 : run (JointEval.check .five) 17356 4 = true := by decide +kernel
private theorem five17360 : run (JointEval.check .five) 17360 4 = true := by decide +kernel
private theorem five17364 : run (JointEval.check .five) 17364 4 = true := by decide +kernel
private theorem five17368 : run (JointEval.check .five) 17368 4 = true := by decide +kernel
private theorem five17372 : run (JointEval.check .five) 17372 4 = true := by decide +kernel
private theorem five17376 : run (JointEval.check .five) 17376 4 = true := by decide +kernel
private theorem five17380 : run (JointEval.check .five) 17380 4 = true := by decide +kernel
private theorem five17384 : run (JointEval.check .five) 17384 4 = true := by decide +kernel
private theorem five17388 : run (JointEval.check .five) 17388 4 = true := by decide +kernel
private theorem five17392 : run (JointEval.check .five) 17392 4 = true := by decide +kernel
private theorem five17396 : run (JointEval.check .five) 17396 4 = true := by decide +kernel
private theorem five17400 : run (JointEval.check .five) 17400 4 = true := by decide +kernel
private theorem five17404 : run (JointEval.check .five) 17404 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 17280 17408 := (join (join (join (join (join (sound five17280) (sound five17284)) (join (sound five17288) (sound five17292))) (join (join (sound five17296) (sound five17300)) (join (sound five17304) (sound five17308)))) (join (join (join (sound five17312) (sound five17316)) (join (sound five17320) (sound five17324))) (join (join (sound five17328) (sound five17332)) (join (sound five17336) (sound five17340))))) (join (join (join (join (sound five17344) (sound five17348)) (join (sound five17352) (sound five17356))) (join (join (sound five17360) (sound five17364)) (join (sound five17368) (sound five17372)))) (join (join (join (sound five17376) (sound five17380)) (join (sound five17384) (sound five17388))) (join (join (sound five17392) (sound five17396)) (join (sound five17400) (sound five17404))))))
end TuranK4Minus.JointShapeChecks7.B135
