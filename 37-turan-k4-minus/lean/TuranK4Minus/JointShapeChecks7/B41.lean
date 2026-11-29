import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B41
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five5248 : run (JointEval.check .five) 5248 4 = true := by decide +kernel
private theorem five5252 : run (JointEval.check .five) 5252 4 = true := by decide +kernel
private theorem five5256 : run (JointEval.check .five) 5256 4 = true := by decide +kernel
private theorem five5260 : run (JointEval.check .five) 5260 4 = true := by decide +kernel
private theorem five5264 : run (JointEval.check .five) 5264 4 = true := by decide +kernel
private theorem five5268 : run (JointEval.check .five) 5268 4 = true := by decide +kernel
private theorem five5272 : run (JointEval.check .five) 5272 4 = true := by decide +kernel
private theorem five5276 : run (JointEval.check .five) 5276 4 = true := by decide +kernel
private theorem five5280 : run (JointEval.check .five) 5280 4 = true := by decide +kernel
private theorem five5284 : run (JointEval.check .five) 5284 4 = true := by decide +kernel
private theorem five5288 : run (JointEval.check .five) 5288 4 = true := by decide +kernel
private theorem five5292 : run (JointEval.check .five) 5292 4 = true := by decide +kernel
private theorem five5296 : run (JointEval.check .five) 5296 4 = true := by decide +kernel
private theorem five5300 : run (JointEval.check .five) 5300 4 = true := by decide +kernel
private theorem five5304 : run (JointEval.check .five) 5304 4 = true := by decide +kernel
private theorem five5308 : run (JointEval.check .five) 5308 4 = true := by decide +kernel
private theorem five5312 : run (JointEval.check .five) 5312 4 = true := by decide +kernel
private theorem five5316 : run (JointEval.check .five) 5316 4 = true := by decide +kernel
private theorem five5320 : run (JointEval.check .five) 5320 4 = true := by decide +kernel
private theorem five5324 : run (JointEval.check .five) 5324 4 = true := by decide +kernel
private theorem five5328 : run (JointEval.check .five) 5328 4 = true := by decide +kernel
private theorem five5332 : run (JointEval.check .five) 5332 4 = true := by decide +kernel
private theorem five5336 : run (JointEval.check .five) 5336 4 = true := by decide +kernel
private theorem five5340 : run (JointEval.check .five) 5340 4 = true := by decide +kernel
private theorem five5344 : run (JointEval.check .five) 5344 4 = true := by decide +kernel
private theorem five5348 : run (JointEval.check .five) 5348 4 = true := by decide +kernel
private theorem five5352 : run (JointEval.check .five) 5352 4 = true := by decide +kernel
private theorem five5356 : run (JointEval.check .five) 5356 4 = true := by decide +kernel
private theorem five5360 : run (JointEval.check .five) 5360 4 = true := by decide +kernel
private theorem five5364 : run (JointEval.check .five) 5364 4 = true := by decide +kernel
private theorem five5368 : run (JointEval.check .five) 5368 4 = true := by decide +kernel
private theorem five5372 : run (JointEval.check .five) 5372 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 5248 5376 := (join (join (join (join (join (sound five5248) (sound five5252)) (join (sound five5256) (sound five5260))) (join (join (sound five5264) (sound five5268)) (join (sound five5272) (sound five5276)))) (join (join (join (sound five5280) (sound five5284)) (join (sound five5288) (sound five5292))) (join (join (sound five5296) (sound five5300)) (join (sound five5304) (sound five5308))))) (join (join (join (join (sound five5312) (sound five5316)) (join (sound five5320) (sound five5324))) (join (join (sound five5328) (sound five5332)) (join (sound five5336) (sound five5340)))) (join (join (join (sound five5344) (sound five5348)) (join (sound five5352) (sound five5356))) (join (join (sound five5360) (sound five5364)) (join (sound five5368) (sound five5372))))))
end TuranK4Minus.JointShapeChecks7.B41
