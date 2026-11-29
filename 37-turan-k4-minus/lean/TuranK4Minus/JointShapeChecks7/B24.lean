import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B24
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five3072 : run (JointEval.check .five) 3072 4 = true := by decide +kernel
private theorem five3076 : run (JointEval.check .five) 3076 4 = true := by decide +kernel
private theorem five3080 : run (JointEval.check .five) 3080 4 = true := by decide +kernel
private theorem five3084 : run (JointEval.check .five) 3084 4 = true := by decide +kernel
private theorem five3088 : run (JointEval.check .five) 3088 4 = true := by decide +kernel
private theorem five3092 : run (JointEval.check .five) 3092 4 = true := by decide +kernel
private theorem five3096 : run (JointEval.check .five) 3096 4 = true := by decide +kernel
private theorem five3100 : run (JointEval.check .five) 3100 4 = true := by decide +kernel
private theorem five3104 : run (JointEval.check .five) 3104 4 = true := by decide +kernel
private theorem five3108 : run (JointEval.check .five) 3108 4 = true := by decide +kernel
private theorem five3112 : run (JointEval.check .five) 3112 4 = true := by decide +kernel
private theorem five3116 : run (JointEval.check .five) 3116 4 = true := by decide +kernel
private theorem five3120 : run (JointEval.check .five) 3120 4 = true := by decide +kernel
private theorem five3124 : run (JointEval.check .five) 3124 4 = true := by decide +kernel
private theorem five3128 : run (JointEval.check .five) 3128 4 = true := by decide +kernel
private theorem five3132 : run (JointEval.check .five) 3132 4 = true := by decide +kernel
private theorem five3136 : run (JointEval.check .five) 3136 4 = true := by decide +kernel
private theorem five3140 : run (JointEval.check .five) 3140 4 = true := by decide +kernel
private theorem five3144 : run (JointEval.check .five) 3144 4 = true := by decide +kernel
private theorem five3148 : run (JointEval.check .five) 3148 4 = true := by decide +kernel
private theorem five3152 : run (JointEval.check .five) 3152 4 = true := by decide +kernel
private theorem five3156 : run (JointEval.check .five) 3156 4 = true := by decide +kernel
private theorem five3160 : run (JointEval.check .five) 3160 4 = true := by decide +kernel
private theorem five3164 : run (JointEval.check .five) 3164 4 = true := by decide +kernel
private theorem five3168 : run (JointEval.check .five) 3168 4 = true := by decide +kernel
private theorem five3172 : run (JointEval.check .five) 3172 4 = true := by decide +kernel
private theorem five3176 : run (JointEval.check .five) 3176 4 = true := by decide +kernel
private theorem five3180 : run (JointEval.check .five) 3180 4 = true := by decide +kernel
private theorem five3184 : run (JointEval.check .five) 3184 4 = true := by decide +kernel
private theorem five3188 : run (JointEval.check .five) 3188 4 = true := by decide +kernel
private theorem five3192 : run (JointEval.check .five) 3192 4 = true := by decide +kernel
private theorem five3196 : run (JointEval.check .five) 3196 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 3072 3200 := (join (join (join (join (join (sound five3072) (sound five3076)) (join (sound five3080) (sound five3084))) (join (join (sound five3088) (sound five3092)) (join (sound five3096) (sound five3100)))) (join (join (join (sound five3104) (sound five3108)) (join (sound five3112) (sound five3116))) (join (join (sound five3120) (sound five3124)) (join (sound five3128) (sound five3132))))) (join (join (join (join (sound five3136) (sound five3140)) (join (sound five3144) (sound five3148))) (join (join (sound five3152) (sound five3156)) (join (sound five3160) (sound five3164)))) (join (join (join (sound five3168) (sound five3172)) (join (sound five3176) (sound five3180))) (join (join (sound five3184) (sound five3188)) (join (sound five3192) (sound five3196))))))
end TuranK4Minus.JointShapeChecks7.B24
