import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B150
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five19200 : run (JointEval.check .five) 19200 4 = true := by decide +kernel
private theorem five19204 : run (JointEval.check .five) 19204 4 = true := by decide +kernel
private theorem five19208 : run (JointEval.check .five) 19208 4 = true := by decide +kernel
private theorem five19212 : run (JointEval.check .five) 19212 4 = true := by decide +kernel
private theorem five19216 : run (JointEval.check .five) 19216 4 = true := by decide +kernel
private theorem five19220 : run (JointEval.check .five) 19220 4 = true := by decide +kernel
private theorem five19224 : run (JointEval.check .five) 19224 4 = true := by decide +kernel
private theorem five19228 : run (JointEval.check .five) 19228 4 = true := by decide +kernel
private theorem five19232 : run (JointEval.check .five) 19232 4 = true := by decide +kernel
private theorem five19236 : run (JointEval.check .five) 19236 4 = true := by decide +kernel
private theorem five19240 : run (JointEval.check .five) 19240 4 = true := by decide +kernel
private theorem five19244 : run (JointEval.check .five) 19244 4 = true := by decide +kernel
private theorem five19248 : run (JointEval.check .five) 19248 4 = true := by decide +kernel
private theorem five19252 : run (JointEval.check .five) 19252 4 = true := by decide +kernel
private theorem five19256 : run (JointEval.check .five) 19256 4 = true := by decide +kernel
private theorem five19260 : run (JointEval.check .five) 19260 4 = true := by decide +kernel
private theorem five19264 : run (JointEval.check .five) 19264 4 = true := by decide +kernel
private theorem five19268 : run (JointEval.check .five) 19268 4 = true := by decide +kernel
private theorem five19272 : run (JointEval.check .five) 19272 4 = true := by decide +kernel
private theorem five19276 : run (JointEval.check .five) 19276 4 = true := by decide +kernel
private theorem five19280 : run (JointEval.check .five) 19280 4 = true := by decide +kernel
private theorem five19284 : run (JointEval.check .five) 19284 4 = true := by decide +kernel
private theorem five19288 : run (JointEval.check .five) 19288 4 = true := by decide +kernel
private theorem five19292 : run (JointEval.check .five) 19292 4 = true := by decide +kernel
private theorem five19296 : run (JointEval.check .five) 19296 4 = true := by decide +kernel
private theorem five19300 : run (JointEval.check .five) 19300 4 = true := by decide +kernel
private theorem five19304 : run (JointEval.check .five) 19304 4 = true := by decide +kernel
private theorem five19308 : run (JointEval.check .five) 19308 4 = true := by decide +kernel
private theorem five19312 : run (JointEval.check .five) 19312 4 = true := by decide +kernel
private theorem five19316 : run (JointEval.check .five) 19316 4 = true := by decide +kernel
private theorem five19320 : run (JointEval.check .five) 19320 4 = true := by decide +kernel
private theorem five19324 : run (JointEval.check .five) 19324 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 19200 19328 := (join (join (join (join (join (sound five19200) (sound five19204)) (join (sound five19208) (sound five19212))) (join (join (sound five19216) (sound five19220)) (join (sound five19224) (sound five19228)))) (join (join (join (sound five19232) (sound five19236)) (join (sound five19240) (sound five19244))) (join (join (sound five19248) (sound five19252)) (join (sound five19256) (sound five19260))))) (join (join (join (join (sound five19264) (sound five19268)) (join (sound five19272) (sound five19276))) (join (join (sound five19280) (sound five19284)) (join (sound five19288) (sound five19292)))) (join (join (join (sound five19296) (sound five19300)) (join (sound five19304) (sound five19308))) (join (join (sound five19312) (sound five19316)) (join (sound five19320) (sound five19324))))))
end TuranK4Minus.JointShapeChecks7.B150
