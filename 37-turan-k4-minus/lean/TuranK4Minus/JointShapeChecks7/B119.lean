import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B119
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five15232 : run (JointEval.check .five) 15232 4 = true := by decide +kernel
private theorem five15236 : run (JointEval.check .five) 15236 4 = true := by decide +kernel
private theorem five15240 : run (JointEval.check .five) 15240 4 = true := by decide +kernel
private theorem five15244 : run (JointEval.check .five) 15244 4 = true := by decide +kernel
private theorem five15248 : run (JointEval.check .five) 15248 4 = true := by decide +kernel
private theorem five15252 : run (JointEval.check .five) 15252 4 = true := by decide +kernel
private theorem five15256 : run (JointEval.check .five) 15256 4 = true := by decide +kernel
private theorem five15260 : run (JointEval.check .five) 15260 4 = true := by decide +kernel
private theorem five15264 : run (JointEval.check .five) 15264 4 = true := by decide +kernel
private theorem five15268 : run (JointEval.check .five) 15268 4 = true := by decide +kernel
private theorem five15272 : run (JointEval.check .five) 15272 4 = true := by decide +kernel
private theorem five15276 : run (JointEval.check .five) 15276 4 = true := by decide +kernel
private theorem five15280 : run (JointEval.check .five) 15280 4 = true := by decide +kernel
private theorem five15284 : run (JointEval.check .five) 15284 4 = true := by decide +kernel
private theorem five15288 : run (JointEval.check .five) 15288 4 = true := by decide +kernel
private theorem five15292 : run (JointEval.check .five) 15292 4 = true := by decide +kernel
private theorem five15296 : run (JointEval.check .five) 15296 4 = true := by decide +kernel
private theorem five15300 : run (JointEval.check .five) 15300 4 = true := by decide +kernel
private theorem five15304 : run (JointEval.check .five) 15304 4 = true := by decide +kernel
private theorem five15308 : run (JointEval.check .five) 15308 4 = true := by decide +kernel
private theorem five15312 : run (JointEval.check .five) 15312 4 = true := by decide +kernel
private theorem five15316 : run (JointEval.check .five) 15316 4 = true := by decide +kernel
private theorem five15320 : run (JointEval.check .five) 15320 4 = true := by decide +kernel
private theorem five15324 : run (JointEval.check .five) 15324 4 = true := by decide +kernel
private theorem five15328 : run (JointEval.check .five) 15328 4 = true := by decide +kernel
private theorem five15332 : run (JointEval.check .five) 15332 4 = true := by decide +kernel
private theorem five15336 : run (JointEval.check .five) 15336 4 = true := by decide +kernel
private theorem five15340 : run (JointEval.check .five) 15340 4 = true := by decide +kernel
private theorem five15344 : run (JointEval.check .five) 15344 4 = true := by decide +kernel
private theorem five15348 : run (JointEval.check .five) 15348 4 = true := by decide +kernel
private theorem five15352 : run (JointEval.check .five) 15352 4 = true := by decide +kernel
private theorem five15356 : run (JointEval.check .five) 15356 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 15232 15360 := (join (join (join (join (join (sound five15232) (sound five15236)) (join (sound five15240) (sound five15244))) (join (join (sound five15248) (sound five15252)) (join (sound five15256) (sound five15260)))) (join (join (join (sound five15264) (sound five15268)) (join (sound five15272) (sound five15276))) (join (join (sound five15280) (sound five15284)) (join (sound five15288) (sound five15292))))) (join (join (join (join (sound five15296) (sound five15300)) (join (sound five15304) (sound five15308))) (join (join (sound five15312) (sound five15316)) (join (sound five15320) (sound five15324)))) (join (join (join (sound five15328) (sound five15332)) (join (sound five15336) (sound five15340))) (join (join (sound five15344) (sound five15348)) (join (sound five15352) (sound five15356))))))
end TuranK4Minus.JointShapeChecks7.B119
