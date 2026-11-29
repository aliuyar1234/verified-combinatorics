import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B56
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five7168 : run (JointEval.check .five) 7168 4 = true := by decide +kernel
private theorem five7172 : run (JointEval.check .five) 7172 4 = true := by decide +kernel
private theorem five7176 : run (JointEval.check .five) 7176 4 = true := by decide +kernel
private theorem five7180 : run (JointEval.check .five) 7180 4 = true := by decide +kernel
private theorem five7184 : run (JointEval.check .five) 7184 4 = true := by decide +kernel
private theorem five7188 : run (JointEval.check .five) 7188 4 = true := by decide +kernel
private theorem five7192 : run (JointEval.check .five) 7192 4 = true := by decide +kernel
private theorem five7196 : run (JointEval.check .five) 7196 4 = true := by decide +kernel
private theorem five7200 : run (JointEval.check .five) 7200 4 = true := by decide +kernel
private theorem five7204 : run (JointEval.check .five) 7204 4 = true := by decide +kernel
private theorem five7208 : run (JointEval.check .five) 7208 4 = true := by decide +kernel
private theorem five7212 : run (JointEval.check .five) 7212 4 = true := by decide +kernel
private theorem five7216 : run (JointEval.check .five) 7216 4 = true := by decide +kernel
private theorem five7220 : run (JointEval.check .five) 7220 4 = true := by decide +kernel
private theorem five7224 : run (JointEval.check .five) 7224 4 = true := by decide +kernel
private theorem five7228 : run (JointEval.check .five) 7228 4 = true := by decide +kernel
private theorem five7232 : run (JointEval.check .five) 7232 4 = true := by decide +kernel
private theorem five7236 : run (JointEval.check .five) 7236 4 = true := by decide +kernel
private theorem five7240 : run (JointEval.check .five) 7240 4 = true := by decide +kernel
private theorem five7244 : run (JointEval.check .five) 7244 4 = true := by decide +kernel
private theorem five7248 : run (JointEval.check .five) 7248 4 = true := by decide +kernel
private theorem five7252 : run (JointEval.check .five) 7252 4 = true := by decide +kernel
private theorem five7256 : run (JointEval.check .five) 7256 4 = true := by decide +kernel
private theorem five7260 : run (JointEval.check .five) 7260 4 = true := by decide +kernel
private theorem five7264 : run (JointEval.check .five) 7264 4 = true := by decide +kernel
private theorem five7268 : run (JointEval.check .five) 7268 4 = true := by decide +kernel
private theorem five7272 : run (JointEval.check .five) 7272 4 = true := by decide +kernel
private theorem five7276 : run (JointEval.check .five) 7276 4 = true := by decide +kernel
private theorem five7280 : run (JointEval.check .five) 7280 4 = true := by decide +kernel
private theorem five7284 : run (JointEval.check .five) 7284 4 = true := by decide +kernel
private theorem five7288 : run (JointEval.check .five) 7288 4 = true := by decide +kernel
private theorem five7292 : run (JointEval.check .five) 7292 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 7168 7296 := (join (join (join (join (join (sound five7168) (sound five7172)) (join (sound five7176) (sound five7180))) (join (join (sound five7184) (sound five7188)) (join (sound five7192) (sound five7196)))) (join (join (join (sound five7200) (sound five7204)) (join (sound five7208) (sound five7212))) (join (join (sound five7216) (sound five7220)) (join (sound five7224) (sound five7228))))) (join (join (join (join (sound five7232) (sound five7236)) (join (sound five7240) (sound five7244))) (join (join (sound five7248) (sound five7252)) (join (sound five7256) (sound five7260)))) (join (join (join (sound five7264) (sound five7268)) (join (sound five7272) (sound five7276))) (join (join (sound five7280) (sound five7284)) (join (sound five7288) (sound five7292))))))
end TuranK4Minus.JointShapeChecks7.B56
