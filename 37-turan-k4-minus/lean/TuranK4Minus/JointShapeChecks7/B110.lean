import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B110
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five14080 : run (JointEval.check .five) 14080 4 = true := by decide +kernel
private theorem five14084 : run (JointEval.check .five) 14084 4 = true := by decide +kernel
private theorem five14088 : run (JointEval.check .five) 14088 4 = true := by decide +kernel
private theorem five14092 : run (JointEval.check .five) 14092 4 = true := by decide +kernel
private theorem five14096 : run (JointEval.check .five) 14096 4 = true := by decide +kernel
private theorem five14100 : run (JointEval.check .five) 14100 4 = true := by decide +kernel
private theorem five14104 : run (JointEval.check .five) 14104 4 = true := by decide +kernel
private theorem five14108 : run (JointEval.check .five) 14108 4 = true := by decide +kernel
private theorem five14112 : run (JointEval.check .five) 14112 4 = true := by decide +kernel
private theorem five14116 : run (JointEval.check .five) 14116 4 = true := by decide +kernel
private theorem five14120 : run (JointEval.check .five) 14120 4 = true := by decide +kernel
private theorem five14124 : run (JointEval.check .five) 14124 4 = true := by decide +kernel
private theorem five14128 : run (JointEval.check .five) 14128 4 = true := by decide +kernel
private theorem five14132 : run (JointEval.check .five) 14132 4 = true := by decide +kernel
private theorem five14136 : run (JointEval.check .five) 14136 4 = true := by decide +kernel
private theorem five14140 : run (JointEval.check .five) 14140 4 = true := by decide +kernel
private theorem five14144 : run (JointEval.check .five) 14144 4 = true := by decide +kernel
private theorem five14148 : run (JointEval.check .five) 14148 4 = true := by decide +kernel
private theorem five14152 : run (JointEval.check .five) 14152 4 = true := by decide +kernel
private theorem five14156 : run (JointEval.check .five) 14156 4 = true := by decide +kernel
private theorem five14160 : run (JointEval.check .five) 14160 4 = true := by decide +kernel
private theorem five14164 : run (JointEval.check .five) 14164 4 = true := by decide +kernel
private theorem five14168 : run (JointEval.check .five) 14168 4 = true := by decide +kernel
private theorem five14172 : run (JointEval.check .five) 14172 4 = true := by decide +kernel
private theorem five14176 : run (JointEval.check .five) 14176 4 = true := by decide +kernel
private theorem five14180 : run (JointEval.check .five) 14180 4 = true := by decide +kernel
private theorem five14184 : run (JointEval.check .five) 14184 4 = true := by decide +kernel
private theorem five14188 : run (JointEval.check .five) 14188 4 = true := by decide +kernel
private theorem five14192 : run (JointEval.check .five) 14192 4 = true := by decide +kernel
private theorem five14196 : run (JointEval.check .five) 14196 4 = true := by decide +kernel
private theorem five14200 : run (JointEval.check .five) 14200 4 = true := by decide +kernel
private theorem five14204 : run (JointEval.check .five) 14204 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 14080 14208 := (join (join (join (join (join (sound five14080) (sound five14084)) (join (sound five14088) (sound five14092))) (join (join (sound five14096) (sound five14100)) (join (sound five14104) (sound five14108)))) (join (join (join (sound five14112) (sound five14116)) (join (sound five14120) (sound five14124))) (join (join (sound five14128) (sound five14132)) (join (sound five14136) (sound five14140))))) (join (join (join (join (sound five14144) (sound five14148)) (join (sound five14152) (sound five14156))) (join (join (sound five14160) (sound five14164)) (join (sound five14168) (sound five14172)))) (join (join (join (sound five14176) (sound five14180)) (join (sound five14184) (sound five14188))) (join (join (sound five14192) (sound five14196)) (join (sound five14200) (sound five14204))))))
end TuranK4Minus.JointShapeChecks7.B110
