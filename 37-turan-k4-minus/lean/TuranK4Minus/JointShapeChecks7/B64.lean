import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B64
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five8192 : run (JointEval.check .five) 8192 4 = true := by decide +kernel
private theorem five8196 : run (JointEval.check .five) 8196 4 = true := by decide +kernel
private theorem five8200 : run (JointEval.check .five) 8200 4 = true := by decide +kernel
private theorem five8204 : run (JointEval.check .five) 8204 4 = true := by decide +kernel
private theorem five8208 : run (JointEval.check .five) 8208 4 = true := by decide +kernel
private theorem five8212 : run (JointEval.check .five) 8212 4 = true := by decide +kernel
private theorem five8216 : run (JointEval.check .five) 8216 4 = true := by decide +kernel
private theorem five8220 : run (JointEval.check .five) 8220 4 = true := by decide +kernel
private theorem five8224 : run (JointEval.check .five) 8224 4 = true := by decide +kernel
private theorem five8228 : run (JointEval.check .five) 8228 4 = true := by decide +kernel
private theorem five8232 : run (JointEval.check .five) 8232 4 = true := by decide +kernel
private theorem five8236 : run (JointEval.check .five) 8236 4 = true := by decide +kernel
private theorem five8240 : run (JointEval.check .five) 8240 4 = true := by decide +kernel
private theorem five8244 : run (JointEval.check .five) 8244 4 = true := by decide +kernel
private theorem five8248 : run (JointEval.check .five) 8248 4 = true := by decide +kernel
private theorem five8252 : run (JointEval.check .five) 8252 4 = true := by decide +kernel
private theorem five8256 : run (JointEval.check .five) 8256 4 = true := by decide +kernel
private theorem five8260 : run (JointEval.check .five) 8260 4 = true := by decide +kernel
private theorem five8264 : run (JointEval.check .five) 8264 4 = true := by decide +kernel
private theorem five8268 : run (JointEval.check .five) 8268 4 = true := by decide +kernel
private theorem five8272 : run (JointEval.check .five) 8272 4 = true := by decide +kernel
private theorem five8276 : run (JointEval.check .five) 8276 4 = true := by decide +kernel
private theorem five8280 : run (JointEval.check .five) 8280 4 = true := by decide +kernel
private theorem five8284 : run (JointEval.check .five) 8284 4 = true := by decide +kernel
private theorem five8288 : run (JointEval.check .five) 8288 4 = true := by decide +kernel
private theorem five8292 : run (JointEval.check .five) 8292 4 = true := by decide +kernel
private theorem five8296 : run (JointEval.check .five) 8296 4 = true := by decide +kernel
private theorem five8300 : run (JointEval.check .five) 8300 4 = true := by decide +kernel
private theorem five8304 : run (JointEval.check .five) 8304 4 = true := by decide +kernel
private theorem five8308 : run (JointEval.check .five) 8308 4 = true := by decide +kernel
private theorem five8312 : run (JointEval.check .five) 8312 4 = true := by decide +kernel
private theorem five8316 : run (JointEval.check .five) 8316 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 8192 8320 := (join (join (join (join (join (sound five8192) (sound five8196)) (join (sound five8200) (sound five8204))) (join (join (sound five8208) (sound five8212)) (join (sound five8216) (sound five8220)))) (join (join (join (sound five8224) (sound five8228)) (join (sound five8232) (sound five8236))) (join (join (sound five8240) (sound five8244)) (join (sound five8248) (sound five8252))))) (join (join (join (join (sound five8256) (sound five8260)) (join (sound five8264) (sound five8268))) (join (join (sound five8272) (sound five8276)) (join (sound five8280) (sound five8284)))) (join (join (join (sound five8288) (sound five8292)) (join (sound five8296) (sound five8300))) (join (join (sound five8304) (sound five8308)) (join (sound five8312) (sound five8316))))))
end TuranK4Minus.JointShapeChecks7.B64
