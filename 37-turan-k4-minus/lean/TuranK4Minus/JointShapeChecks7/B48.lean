import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B48
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five6144 : run (JointEval.check .five) 6144 4 = true := by decide +kernel
private theorem five6148 : run (JointEval.check .five) 6148 4 = true := by decide +kernel
private theorem five6152 : run (JointEval.check .five) 6152 4 = true := by decide +kernel
private theorem five6156 : run (JointEval.check .five) 6156 4 = true := by decide +kernel
private theorem five6160 : run (JointEval.check .five) 6160 4 = true := by decide +kernel
private theorem five6164 : run (JointEval.check .five) 6164 4 = true := by decide +kernel
private theorem five6168 : run (JointEval.check .five) 6168 4 = true := by decide +kernel
private theorem five6172 : run (JointEval.check .five) 6172 4 = true := by decide +kernel
private theorem five6176 : run (JointEval.check .five) 6176 4 = true := by decide +kernel
private theorem five6180 : run (JointEval.check .five) 6180 4 = true := by decide +kernel
private theorem five6184 : run (JointEval.check .five) 6184 4 = true := by decide +kernel
private theorem five6188 : run (JointEval.check .five) 6188 4 = true := by decide +kernel
private theorem five6192 : run (JointEval.check .five) 6192 4 = true := by decide +kernel
private theorem five6196 : run (JointEval.check .five) 6196 4 = true := by decide +kernel
private theorem five6200 : run (JointEval.check .five) 6200 4 = true := by decide +kernel
private theorem five6204 : run (JointEval.check .five) 6204 4 = true := by decide +kernel
private theorem five6208 : run (JointEval.check .five) 6208 4 = true := by decide +kernel
private theorem five6212 : run (JointEval.check .five) 6212 4 = true := by decide +kernel
private theorem five6216 : run (JointEval.check .five) 6216 4 = true := by decide +kernel
private theorem five6220 : run (JointEval.check .five) 6220 4 = true := by decide +kernel
private theorem five6224 : run (JointEval.check .five) 6224 4 = true := by decide +kernel
private theorem five6228 : run (JointEval.check .five) 6228 4 = true := by decide +kernel
private theorem five6232 : run (JointEval.check .five) 6232 4 = true := by decide +kernel
private theorem five6236 : run (JointEval.check .five) 6236 4 = true := by decide +kernel
private theorem five6240 : run (JointEval.check .five) 6240 4 = true := by decide +kernel
private theorem five6244 : run (JointEval.check .five) 6244 4 = true := by decide +kernel
private theorem five6248 : run (JointEval.check .five) 6248 4 = true := by decide +kernel
private theorem five6252 : run (JointEval.check .five) 6252 4 = true := by decide +kernel
private theorem five6256 : run (JointEval.check .five) 6256 4 = true := by decide +kernel
private theorem five6260 : run (JointEval.check .five) 6260 4 = true := by decide +kernel
private theorem five6264 : run (JointEval.check .five) 6264 4 = true := by decide +kernel
private theorem five6268 : run (JointEval.check .five) 6268 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 6144 6272 := (join (join (join (join (join (sound five6144) (sound five6148)) (join (sound five6152) (sound five6156))) (join (join (sound five6160) (sound five6164)) (join (sound five6168) (sound five6172)))) (join (join (join (sound five6176) (sound five6180)) (join (sound five6184) (sound five6188))) (join (join (sound five6192) (sound five6196)) (join (sound five6200) (sound five6204))))) (join (join (join (join (sound five6208) (sound five6212)) (join (sound five6216) (sound five6220))) (join (join (sound five6224) (sound five6228)) (join (sound five6232) (sound five6236)))) (join (join (join (sound five6240) (sound five6244)) (join (sound five6248) (sound five6252))) (join (join (sound five6256) (sound five6260)) (join (sound five6264) (sound five6268))))))
end TuranK4Minus.JointShapeChecks7.B48
