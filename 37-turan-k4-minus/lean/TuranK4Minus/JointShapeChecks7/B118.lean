import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B118
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five15104 : run (JointEval.check .five) 15104 4 = true := by decide +kernel
private theorem five15108 : run (JointEval.check .five) 15108 4 = true := by decide +kernel
private theorem five15112 : run (JointEval.check .five) 15112 4 = true := by decide +kernel
private theorem five15116 : run (JointEval.check .five) 15116 4 = true := by decide +kernel
private theorem five15120 : run (JointEval.check .five) 15120 4 = true := by decide +kernel
private theorem five15124 : run (JointEval.check .five) 15124 4 = true := by decide +kernel
private theorem five15128 : run (JointEval.check .five) 15128 4 = true := by decide +kernel
private theorem five15132 : run (JointEval.check .five) 15132 4 = true := by decide +kernel
private theorem five15136 : run (JointEval.check .five) 15136 4 = true := by decide +kernel
private theorem five15140 : run (JointEval.check .five) 15140 4 = true := by decide +kernel
private theorem five15144 : run (JointEval.check .five) 15144 4 = true := by decide +kernel
private theorem five15148 : run (JointEval.check .five) 15148 4 = true := by decide +kernel
private theorem five15152 : run (JointEval.check .five) 15152 4 = true := by decide +kernel
private theorem five15156 : run (JointEval.check .five) 15156 4 = true := by decide +kernel
private theorem five15160 : run (JointEval.check .five) 15160 4 = true := by decide +kernel
private theorem five15164 : run (JointEval.check .five) 15164 4 = true := by decide +kernel
private theorem five15168 : run (JointEval.check .five) 15168 4 = true := by decide +kernel
private theorem five15172 : run (JointEval.check .five) 15172 4 = true := by decide +kernel
private theorem five15176 : run (JointEval.check .five) 15176 4 = true := by decide +kernel
private theorem five15180 : run (JointEval.check .five) 15180 4 = true := by decide +kernel
private theorem five15184 : run (JointEval.check .five) 15184 4 = true := by decide +kernel
private theorem five15188 : run (JointEval.check .five) 15188 4 = true := by decide +kernel
private theorem five15192 : run (JointEval.check .five) 15192 4 = true := by decide +kernel
private theorem five15196 : run (JointEval.check .five) 15196 4 = true := by decide +kernel
private theorem five15200 : run (JointEval.check .five) 15200 4 = true := by decide +kernel
private theorem five15204 : run (JointEval.check .five) 15204 4 = true := by decide +kernel
private theorem five15208 : run (JointEval.check .five) 15208 4 = true := by decide +kernel
private theorem five15212 : run (JointEval.check .five) 15212 4 = true := by decide +kernel
private theorem five15216 : run (JointEval.check .five) 15216 4 = true := by decide +kernel
private theorem five15220 : run (JointEval.check .five) 15220 4 = true := by decide +kernel
private theorem five15224 : run (JointEval.check .five) 15224 4 = true := by decide +kernel
private theorem five15228 : run (JointEval.check .five) 15228 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 15104 15232 := (join (join (join (join (join (sound five15104) (sound five15108)) (join (sound five15112) (sound five15116))) (join (join (sound five15120) (sound five15124)) (join (sound five15128) (sound five15132)))) (join (join (join (sound five15136) (sound five15140)) (join (sound five15144) (sound five15148))) (join (join (sound five15152) (sound five15156)) (join (sound five15160) (sound five15164))))) (join (join (join (join (sound five15168) (sound five15172)) (join (sound five15176) (sound five15180))) (join (join (sound five15184) (sound five15188)) (join (sound five15192) (sound five15196)))) (join (join (join (sound five15200) (sound five15204)) (join (sound five15208) (sound five15212))) (join (join (sound five15216) (sound five15220)) (join (sound five15224) (sound five15228))))))
end TuranK4Minus.JointShapeChecks7.B118
