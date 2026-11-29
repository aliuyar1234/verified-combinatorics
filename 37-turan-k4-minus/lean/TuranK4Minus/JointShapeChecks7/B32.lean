import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B32
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five4096 : run (JointEval.check .five) 4096 4 = true := by decide +kernel
private theorem five4100 : run (JointEval.check .five) 4100 4 = true := by decide +kernel
private theorem five4104 : run (JointEval.check .five) 4104 4 = true := by decide +kernel
private theorem five4108 : run (JointEval.check .five) 4108 4 = true := by decide +kernel
private theorem five4112 : run (JointEval.check .five) 4112 4 = true := by decide +kernel
private theorem five4116 : run (JointEval.check .five) 4116 4 = true := by decide +kernel
private theorem five4120 : run (JointEval.check .five) 4120 4 = true := by decide +kernel
private theorem five4124 : run (JointEval.check .five) 4124 4 = true := by decide +kernel
private theorem five4128 : run (JointEval.check .five) 4128 4 = true := by decide +kernel
private theorem five4132 : run (JointEval.check .five) 4132 4 = true := by decide +kernel
private theorem five4136 : run (JointEval.check .five) 4136 4 = true := by decide +kernel
private theorem five4140 : run (JointEval.check .five) 4140 4 = true := by decide +kernel
private theorem five4144 : run (JointEval.check .five) 4144 4 = true := by decide +kernel
private theorem five4148 : run (JointEval.check .five) 4148 4 = true := by decide +kernel
private theorem five4152 : run (JointEval.check .five) 4152 4 = true := by decide +kernel
private theorem five4156 : run (JointEval.check .five) 4156 4 = true := by decide +kernel
private theorem five4160 : run (JointEval.check .five) 4160 4 = true := by decide +kernel
private theorem five4164 : run (JointEval.check .five) 4164 4 = true := by decide +kernel
private theorem five4168 : run (JointEval.check .five) 4168 4 = true := by decide +kernel
private theorem five4172 : run (JointEval.check .five) 4172 4 = true := by decide +kernel
private theorem five4176 : run (JointEval.check .five) 4176 4 = true := by decide +kernel
private theorem five4180 : run (JointEval.check .five) 4180 4 = true := by decide +kernel
private theorem five4184 : run (JointEval.check .five) 4184 4 = true := by decide +kernel
private theorem five4188 : run (JointEval.check .five) 4188 4 = true := by decide +kernel
private theorem five4192 : run (JointEval.check .five) 4192 4 = true := by decide +kernel
private theorem five4196 : run (JointEval.check .five) 4196 4 = true := by decide +kernel
private theorem five4200 : run (JointEval.check .five) 4200 4 = true := by decide +kernel
private theorem five4204 : run (JointEval.check .five) 4204 4 = true := by decide +kernel
private theorem five4208 : run (JointEval.check .five) 4208 4 = true := by decide +kernel
private theorem five4212 : run (JointEval.check .five) 4212 4 = true := by decide +kernel
private theorem five4216 : run (JointEval.check .five) 4216 4 = true := by decide +kernel
private theorem five4220 : run (JointEval.check .five) 4220 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 4096 4224 := (join (join (join (join (join (sound five4096) (sound five4100)) (join (sound five4104) (sound five4108))) (join (join (sound five4112) (sound five4116)) (join (sound five4120) (sound five4124)))) (join (join (join (sound five4128) (sound five4132)) (join (sound five4136) (sound five4140))) (join (join (sound five4144) (sound five4148)) (join (sound five4152) (sound five4156))))) (join (join (join (join (sound five4160) (sound five4164)) (join (sound five4168) (sound five4172))) (join (join (sound five4176) (sound five4180)) (join (sound five4184) (sound five4188)))) (join (join (join (sound five4192) (sound five4196)) (join (sound five4200) (sound five4204))) (join (join (sound five4208) (sound five4212)) (join (sound five4216) (sound five4220))))))
end TuranK4Minus.JointShapeChecks7.B32
