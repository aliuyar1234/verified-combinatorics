import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B177
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five22656 : run (JointEval.check .five) 22656 4 = true := by decide +kernel
private theorem five22660 : run (JointEval.check .five) 22660 4 = true := by decide +kernel
private theorem five22664 : run (JointEval.check .five) 22664 4 = true := by decide +kernel
private theorem five22668 : run (JointEval.check .five) 22668 4 = true := by decide +kernel
private theorem five22672 : run (JointEval.check .five) 22672 4 = true := by decide +kernel
private theorem five22676 : run (JointEval.check .five) 22676 4 = true := by decide +kernel
private theorem five22680 : run (JointEval.check .five) 22680 2 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 22656 22682 := (join (join (sound five22656) (join (sound five22660) (sound five22664))) (join (join (sound five22668) (sound five22672)) (join (sound five22676) (sound five22680))))
end TuranK4Minus.JointShapeChecks7.B177
