import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B33
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five4224 : run (JointEval.check .five) 4224 4 = true := by decide +kernel
private theorem five4228 : run (JointEval.check .five) 4228 4 = true := by decide +kernel
private theorem five4232 : run (JointEval.check .five) 4232 4 = true := by decide +kernel
private theorem five4236 : run (JointEval.check .five) 4236 4 = true := by decide +kernel
private theorem five4240 : run (JointEval.check .five) 4240 4 = true := by decide +kernel
private theorem five4244 : run (JointEval.check .five) 4244 4 = true := by decide +kernel
private theorem five4248 : run (JointEval.check .five) 4248 4 = true := by decide +kernel
private theorem five4252 : run (JointEval.check .five) 4252 4 = true := by decide +kernel
private theorem five4256 : run (JointEval.check .five) 4256 4 = true := by decide +kernel
private theorem five4260 : run (JointEval.check .five) 4260 4 = true := by decide +kernel
private theorem five4264 : run (JointEval.check .five) 4264 4 = true := by decide +kernel
private theorem five4268 : run (JointEval.check .five) 4268 4 = true := by decide +kernel
private theorem five4272 : run (JointEval.check .five) 4272 4 = true := by decide +kernel
private theorem five4276 : run (JointEval.check .five) 4276 4 = true := by decide +kernel
private theorem five4280 : run (JointEval.check .five) 4280 4 = true := by decide +kernel
private theorem five4284 : run (JointEval.check .five) 4284 4 = true := by decide +kernel
private theorem five4288 : run (JointEval.check .five) 4288 4 = true := by decide +kernel
private theorem five4292 : run (JointEval.check .five) 4292 4 = true := by decide +kernel
private theorem five4296 : run (JointEval.check .five) 4296 4 = true := by decide +kernel
private theorem five4300 : run (JointEval.check .five) 4300 4 = true := by decide +kernel
private theorem five4304 : run (JointEval.check .five) 4304 4 = true := by decide +kernel
private theorem five4308 : run (JointEval.check .five) 4308 4 = true := by decide +kernel
private theorem five4312 : run (JointEval.check .five) 4312 4 = true := by decide +kernel
private theorem five4316 : run (JointEval.check .five) 4316 4 = true := by decide +kernel
private theorem five4320 : run (JointEval.check .five) 4320 4 = true := by decide +kernel
private theorem five4324 : run (JointEval.check .five) 4324 4 = true := by decide +kernel
private theorem five4328 : run (JointEval.check .five) 4328 4 = true := by decide +kernel
private theorem five4332 : run (JointEval.check .five) 4332 4 = true := by decide +kernel
private theorem five4336 : run (JointEval.check .five) 4336 4 = true := by decide +kernel
private theorem five4340 : run (JointEval.check .five) 4340 4 = true := by decide +kernel
private theorem five4344 : run (JointEval.check .five) 4344 4 = true := by decide +kernel
private theorem five4348 : run (JointEval.check .five) 4348 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 4224 4352 := (join (join (join (join (join (sound five4224) (sound five4228)) (join (sound five4232) (sound five4236))) (join (join (sound five4240) (sound five4244)) (join (sound five4248) (sound five4252)))) (join (join (join (sound five4256) (sound five4260)) (join (sound five4264) (sound five4268))) (join (join (sound five4272) (sound five4276)) (join (sound five4280) (sound five4284))))) (join (join (join (join (sound five4288) (sound five4292)) (join (sound five4296) (sound five4300))) (join (join (sound five4304) (sound five4308)) (join (sound five4312) (sound five4316)))) (join (join (join (sound five4320) (sound five4324)) (join (sound five4328) (sound five4332))) (join (join (sound five4336) (sound five4340)) (join (sound five4344) (sound five4348))))))
end TuranK4Minus.JointShapeChecks7.B33
