import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B126
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five16128 : run (JointEval.check .five) 16128 4 = true := by decide +kernel
private theorem five16132 : run (JointEval.check .five) 16132 4 = true := by decide +kernel
private theorem five16136 : run (JointEval.check .five) 16136 4 = true := by decide +kernel
private theorem five16140 : run (JointEval.check .five) 16140 4 = true := by decide +kernel
private theorem five16144 : run (JointEval.check .five) 16144 4 = true := by decide +kernel
private theorem five16148 : run (JointEval.check .five) 16148 4 = true := by decide +kernel
private theorem five16152 : run (JointEval.check .five) 16152 4 = true := by decide +kernel
private theorem five16156 : run (JointEval.check .five) 16156 4 = true := by decide +kernel
private theorem five16160 : run (JointEval.check .five) 16160 4 = true := by decide +kernel
private theorem five16164 : run (JointEval.check .five) 16164 4 = true := by decide +kernel
private theorem five16168 : run (JointEval.check .five) 16168 4 = true := by decide +kernel
private theorem five16172 : run (JointEval.check .five) 16172 4 = true := by decide +kernel
private theorem five16176 : run (JointEval.check .five) 16176 4 = true := by decide +kernel
private theorem five16180 : run (JointEval.check .five) 16180 4 = true := by decide +kernel
private theorem five16184 : run (JointEval.check .five) 16184 4 = true := by decide +kernel
private theorem five16188 : run (JointEval.check .five) 16188 4 = true := by decide +kernel
private theorem five16192 : run (JointEval.check .five) 16192 4 = true := by decide +kernel
private theorem five16196 : run (JointEval.check .five) 16196 4 = true := by decide +kernel
private theorem five16200 : run (JointEval.check .five) 16200 4 = true := by decide +kernel
private theorem five16204 : run (JointEval.check .five) 16204 4 = true := by decide +kernel
private theorem five16208 : run (JointEval.check .five) 16208 4 = true := by decide +kernel
private theorem five16212 : run (JointEval.check .five) 16212 4 = true := by decide +kernel
private theorem five16216 : run (JointEval.check .five) 16216 4 = true := by decide +kernel
private theorem five16220 : run (JointEval.check .five) 16220 4 = true := by decide +kernel
private theorem five16224 : run (JointEval.check .five) 16224 4 = true := by decide +kernel
private theorem five16228 : run (JointEval.check .five) 16228 4 = true := by decide +kernel
private theorem five16232 : run (JointEval.check .five) 16232 4 = true := by decide +kernel
private theorem five16236 : run (JointEval.check .five) 16236 4 = true := by decide +kernel
private theorem five16240 : run (JointEval.check .five) 16240 4 = true := by decide +kernel
private theorem five16244 : run (JointEval.check .five) 16244 4 = true := by decide +kernel
private theorem five16248 : run (JointEval.check .five) 16248 4 = true := by decide +kernel
private theorem five16252 : run (JointEval.check .five) 16252 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 16128 16256 := (join (join (join (join (join (sound five16128) (sound five16132)) (join (sound five16136) (sound five16140))) (join (join (sound five16144) (sound five16148)) (join (sound five16152) (sound five16156)))) (join (join (join (sound five16160) (sound five16164)) (join (sound five16168) (sound five16172))) (join (join (sound five16176) (sound five16180)) (join (sound five16184) (sound five16188))))) (join (join (join (join (sound five16192) (sound five16196)) (join (sound five16200) (sound five16204))) (join (join (sound five16208) (sound five16212)) (join (sound five16216) (sound five16220)))) (join (join (join (sound five16224) (sound five16228)) (join (sound five16232) (sound five16236))) (join (join (sound five16240) (sound five16244)) (join (sound five16248) (sound five16252))))))
end TuranK4Minus.JointShapeChecks7.B126
