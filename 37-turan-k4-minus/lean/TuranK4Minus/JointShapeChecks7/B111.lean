import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B111
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five14208 : run (JointEval.check .five) 14208 4 = true := by decide +kernel
private theorem five14212 : run (JointEval.check .five) 14212 4 = true := by decide +kernel
private theorem five14216 : run (JointEval.check .five) 14216 4 = true := by decide +kernel
private theorem five14220 : run (JointEval.check .five) 14220 4 = true := by decide +kernel
private theorem five14224 : run (JointEval.check .five) 14224 4 = true := by decide +kernel
private theorem five14228 : run (JointEval.check .five) 14228 4 = true := by decide +kernel
private theorem five14232 : run (JointEval.check .five) 14232 4 = true := by decide +kernel
private theorem five14236 : run (JointEval.check .five) 14236 4 = true := by decide +kernel
private theorem five14240 : run (JointEval.check .five) 14240 4 = true := by decide +kernel
private theorem five14244 : run (JointEval.check .five) 14244 4 = true := by decide +kernel
private theorem five14248 : run (JointEval.check .five) 14248 4 = true := by decide +kernel
private theorem five14252 : run (JointEval.check .five) 14252 4 = true := by decide +kernel
private theorem five14256 : run (JointEval.check .five) 14256 4 = true := by decide +kernel
private theorem five14260 : run (JointEval.check .five) 14260 4 = true := by decide +kernel
private theorem five14264 : run (JointEval.check .five) 14264 4 = true := by decide +kernel
private theorem five14268 : run (JointEval.check .five) 14268 4 = true := by decide +kernel
private theorem five14272 : run (JointEval.check .five) 14272 4 = true := by decide +kernel
private theorem five14276 : run (JointEval.check .five) 14276 4 = true := by decide +kernel
private theorem five14280 : run (JointEval.check .five) 14280 4 = true := by decide +kernel
private theorem five14284 : run (JointEval.check .five) 14284 4 = true := by decide +kernel
private theorem five14288 : run (JointEval.check .five) 14288 4 = true := by decide +kernel
private theorem five14292 : run (JointEval.check .five) 14292 4 = true := by decide +kernel
private theorem five14296 : run (JointEval.check .five) 14296 4 = true := by decide +kernel
private theorem five14300 : run (JointEval.check .five) 14300 4 = true := by decide +kernel
private theorem five14304 : run (JointEval.check .five) 14304 4 = true := by decide +kernel
private theorem five14308 : run (JointEval.check .five) 14308 4 = true := by decide +kernel
private theorem five14312 : run (JointEval.check .five) 14312 4 = true := by decide +kernel
private theorem five14316 : run (JointEval.check .five) 14316 4 = true := by decide +kernel
private theorem five14320 : run (JointEval.check .five) 14320 4 = true := by decide +kernel
private theorem five14324 : run (JointEval.check .five) 14324 4 = true := by decide +kernel
private theorem five14328 : run (JointEval.check .five) 14328 4 = true := by decide +kernel
private theorem five14332 : run (JointEval.check .five) 14332 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 14208 14336 := (join (join (join (join (join (sound five14208) (sound five14212)) (join (sound five14216) (sound five14220))) (join (join (sound five14224) (sound five14228)) (join (sound five14232) (sound five14236)))) (join (join (join (sound five14240) (sound five14244)) (join (sound five14248) (sound five14252))) (join (join (sound five14256) (sound five14260)) (join (sound five14264) (sound five14268))))) (join (join (join (join (sound five14272) (sound five14276)) (join (sound five14280) (sound five14284))) (join (join (sound five14288) (sound five14292)) (join (sound five14296) (sound five14300)))) (join (join (join (sound five14304) (sound five14308)) (join (sound five14312) (sound five14316))) (join (join (sound five14320) (sound five14324)) (join (sound five14328) (sound five14332))))))
end TuranK4Minus.JointShapeChecks7.B111
