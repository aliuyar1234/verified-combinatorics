import TuranK4Minus.JointEval
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.JointShapeChecks7.B26
open CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five3328 : run (JointEval.check .five) 3328 4 = true := by decide +kernel
private theorem five3332 : run (JointEval.check .five) 3332 4 = true := by decide +kernel
private theorem five3336 : run (JointEval.check .five) 3336 4 = true := by decide +kernel
private theorem five3340 : run (JointEval.check .five) 3340 4 = true := by decide +kernel
private theorem five3344 : run (JointEval.check .five) 3344 4 = true := by decide +kernel
private theorem five3348 : run (JointEval.check .five) 3348 4 = true := by decide +kernel
private theorem five3352 : run (JointEval.check .five) 3352 4 = true := by decide +kernel
private theorem five3356 : run (JointEval.check .five) 3356 4 = true := by decide +kernel
private theorem five3360 : run (JointEval.check .five) 3360 4 = true := by decide +kernel
private theorem five3364 : run (JointEval.check .five) 3364 4 = true := by decide +kernel
private theorem five3368 : run (JointEval.check .five) 3368 4 = true := by decide +kernel
private theorem five3372 : run (JointEval.check .five) 3372 4 = true := by decide +kernel
private theorem five3376 : run (JointEval.check .five) 3376 4 = true := by decide +kernel
private theorem five3380 : run (JointEval.check .five) 3380 4 = true := by decide +kernel
private theorem five3384 : run (JointEval.check .five) 3384 4 = true := by decide +kernel
private theorem five3388 : run (JointEval.check .five) 3388 4 = true := by decide +kernel
private theorem five3392 : run (JointEval.check .five) 3392 4 = true := by decide +kernel
private theorem five3396 : run (JointEval.check .five) 3396 4 = true := by decide +kernel
private theorem five3400 : run (JointEval.check .five) 3400 4 = true := by decide +kernel
private theorem five3404 : run (JointEval.check .five) 3404 4 = true := by decide +kernel
private theorem five3408 : run (JointEval.check .five) 3408 4 = true := by decide +kernel
private theorem five3412 : run (JointEval.check .five) 3412 4 = true := by decide +kernel
private theorem five3416 : run (JointEval.check .five) 3416 4 = true := by decide +kernel
private theorem five3420 : run (JointEval.check .five) 3420 4 = true := by decide +kernel
private theorem five3424 : run (JointEval.check .five) 3424 4 = true := by decide +kernel
private theorem five3428 : run (JointEval.check .five) 3428 4 = true := by decide +kernel
private theorem five3432 : run (JointEval.check .five) 3432 4 = true := by decide +kernel
private theorem five3436 : run (JointEval.check .five) 3436 4 = true := by decide +kernel
private theorem five3440 : run (JointEval.check .five) 3440 4 = true := by decide +kernel
private theorem five3444 : run (JointEval.check .five) 3444 4 = true := by decide +kernel
private theorem five3448 : run (JointEval.check .five) 3448 4 = true := by decide +kernel
private theorem five3452 : run (JointEval.check .five) 3452 4 = true := by decide +kernel
theorem five : Span (JointEval.check .five) 3328 3456 := (join (join (join (join (join (sound five3328) (sound five3332)) (join (sound five3336) (sound five3340))) (join (join (sound five3344) (sound five3348)) (join (sound five3352) (sound five3356)))) (join (join (join (sound five3360) (sound five3364)) (join (sound five3368) (sound five3372))) (join (join (sound five3376) (sound five3380)) (join (sound five3384) (sound five3388))))) (join (join (join (join (sound five3392) (sound five3396)) (join (sound five3400) (sound five3404))) (join (join (sound five3408) (sound five3412)) (join (sound five3416) (sound five3420)))) (join (join (join (sound five3424) (sound five3428)) (join (sound five3432) (sound five3436))) (join (join (sound five3440) (sound five3444)) (join (sound five3448) (sound five3452))))))
end TuranK4Minus.JointShapeChecks7.B26
