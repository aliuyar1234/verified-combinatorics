import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B158
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five20224 : run (JointEval.check .five) 20224 4 = true := by decide +kernel
private theorem five20228 : run (JointEval.check .five) 20228 4 = true := by decide +kernel
private theorem five20232 : run (JointEval.check .five) 20232 4 = true := by decide +kernel
private theorem five20236 : run (JointEval.check .five) 20236 4 = true := by decide +kernel
private theorem five20240 : run (JointEval.check .five) 20240 4 = true := by decide +kernel
private theorem five20244 : run (JointEval.check .five) 20244 4 = true := by decide +kernel
private theorem five20248 : run (JointEval.check .five) 20248 4 = true := by decide +kernel
private theorem five20252 : run (JointEval.check .five) 20252 4 = true := by decide +kernel
private theorem five20256 : run (JointEval.check .five) 20256 4 = true := by decide +kernel
private theorem five20260 : run (JointEval.check .five) 20260 4 = true := by decide +kernel
private theorem five20264 : run (JointEval.check .five) 20264 4 = true := by decide +kernel
private theorem five20268 : run (JointEval.check .five) 20268 4 = true := by decide +kernel
private theorem five20272 : run (JointEval.check .five) 20272 4 = true := by decide +kernel
private theorem five20276 : run (JointEval.check .five) 20276 4 = true := by decide +kernel
private theorem five20280 : run (JointEval.check .five) 20280 4 = true := by decide +kernel
private theorem five20284 : run (JointEval.check .five) 20284 4 = true := by decide +kernel
private theorem five20288 : run (JointEval.check .five) 20288 4 = true := by decide +kernel
private theorem five20292 : run (JointEval.check .five) 20292 4 = true := by decide +kernel
private theorem five20296 : run (JointEval.check .five) 20296 4 = true := by decide +kernel
private theorem five20300 : run (JointEval.check .five) 20300 4 = true := by decide +kernel
private theorem five20304 : run (JointEval.check .five) 20304 4 = true := by decide +kernel
private theorem five20308 : run (JointEval.check .five) 20308 4 = true := by decide +kernel
private theorem five20312 : run (JointEval.check .five) 20312 4 = true := by decide +kernel
private theorem five20316 : run (JointEval.check .five) 20316 4 = true := by decide +kernel
private theorem five20320 : run (JointEval.check .five) 20320 4 = true := by decide +kernel
private theorem five20324 : run (JointEval.check .five) 20324 4 = true := by decide +kernel
private theorem five20328 : run (JointEval.check .five) 20328 4 = true := by decide +kernel
private theorem five20332 : run (JointEval.check .five) 20332 4 = true := by decide +kernel
private theorem five20336 : run (JointEval.check .five) 20336 4 = true := by decide +kernel
private theorem five20340 : run (JointEval.check .five) 20340 4 = true := by decide +kernel
private theorem five20344 : run (JointEval.check .five) 20344 4 = true := by decide +kernel
private theorem five20348 : run (JointEval.check .five) 20348 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 20224 20352 := (join (join (join (join (join (sound five20224) (sound five20228)) (join (sound five20232) (sound five20236))) (join (join (sound five20240) (sound five20244)) (join (sound five20248) (sound five20252)))) (join (join (join (sound five20256) (sound five20260)) (join (sound five20264) (sound five20268))) (join (join (sound five20272) (sound five20276)) (join (sound five20280) (sound five20284))))) (join (join (join (join (sound five20288) (sound five20292)) (join (sound five20296) (sound five20300))) (join (join (sound five20304) (sound five20308)) (join (sound five20312) (sound five20316)))) (join (join (join (sound five20320) (sound five20324)) (join (sound five20328) (sound five20332))) (join (join (sound five20336) (sound five20340)) (join (sound five20344) (sound five20348))))))
end TuranK4Minus.JointShapeChecks7.B158
