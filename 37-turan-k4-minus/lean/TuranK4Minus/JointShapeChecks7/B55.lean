import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B55
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five7040 : run (JointEval.check .five) 7040 4 = true := by decide +kernel
private theorem five7044 : run (JointEval.check .five) 7044 4 = true := by decide +kernel
private theorem five7048 : run (JointEval.check .five) 7048 4 = true := by decide +kernel
private theorem five7052 : run (JointEval.check .five) 7052 4 = true := by decide +kernel
private theorem five7056 : run (JointEval.check .five) 7056 4 = true := by decide +kernel
private theorem five7060 : run (JointEval.check .five) 7060 4 = true := by decide +kernel
private theorem five7064 : run (JointEval.check .five) 7064 4 = true := by decide +kernel
private theorem five7068 : run (JointEval.check .five) 7068 4 = true := by decide +kernel
private theorem five7072 : run (JointEval.check .five) 7072 4 = true := by decide +kernel
private theorem five7076 : run (JointEval.check .five) 7076 4 = true := by decide +kernel
private theorem five7080 : run (JointEval.check .five) 7080 4 = true := by decide +kernel
private theorem five7084 : run (JointEval.check .five) 7084 4 = true := by decide +kernel
private theorem five7088 : run (JointEval.check .five) 7088 4 = true := by decide +kernel
private theorem five7092 : run (JointEval.check .five) 7092 4 = true := by decide +kernel
private theorem five7096 : run (JointEval.check .five) 7096 4 = true := by decide +kernel
private theorem five7100 : run (JointEval.check .five) 7100 4 = true := by decide +kernel
private theorem five7104 : run (JointEval.check .five) 7104 4 = true := by decide +kernel
private theorem five7108 : run (JointEval.check .five) 7108 4 = true := by decide +kernel
private theorem five7112 : run (JointEval.check .five) 7112 4 = true := by decide +kernel
private theorem five7116 : run (JointEval.check .five) 7116 4 = true := by decide +kernel
private theorem five7120 : run (JointEval.check .five) 7120 4 = true := by decide +kernel
private theorem five7124 : run (JointEval.check .five) 7124 4 = true := by decide +kernel
private theorem five7128 : run (JointEval.check .five) 7128 4 = true := by decide +kernel
private theorem five7132 : run (JointEval.check .five) 7132 4 = true := by decide +kernel
private theorem five7136 : run (JointEval.check .five) 7136 4 = true := by decide +kernel
private theorem five7140 : run (JointEval.check .five) 7140 4 = true := by decide +kernel
private theorem five7144 : run (JointEval.check .five) 7144 4 = true := by decide +kernel
private theorem five7148 : run (JointEval.check .five) 7148 4 = true := by decide +kernel
private theorem five7152 : run (JointEval.check .five) 7152 4 = true := by decide +kernel
private theorem five7156 : run (JointEval.check .five) 7156 4 = true := by decide +kernel
private theorem five7160 : run (JointEval.check .five) 7160 4 = true := by decide +kernel
private theorem five7164 : run (JointEval.check .five) 7164 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 7040 7168 := (join (join (join (join (join (sound five7040) (sound five7044)) (join (sound five7048) (sound five7052))) (join (join (sound five7056) (sound five7060)) (join (sound five7064) (sound five7068)))) (join (join (join (sound five7072) (sound five7076)) (join (sound five7080) (sound five7084))) (join (join (sound five7088) (sound five7092)) (join (sound five7096) (sound five7100))))) (join (join (join (join (sound five7104) (sound five7108)) (join (sound five7112) (sound five7116))) (join (join (sound five7120) (sound five7124)) (join (sound five7128) (sound five7132)))) (join (join (join (sound five7136) (sound five7140)) (join (sound five7144) (sound five7148))) (join (join (sound five7152) (sound five7156)) (join (sound five7160) (sound five7164))))))
end TuranK4Minus.JointShapeChecks7.B55
