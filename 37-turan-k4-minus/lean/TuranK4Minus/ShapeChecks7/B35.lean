import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B35
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five3360 : run (FastFive.check .five) 3360 4 = true := by decide +kernel
private theorem five3364 : run (FastFive.check .five) 3364 4 = true := by decide +kernel
private theorem five3368 : run (FastFive.check .five) 3368 4 = true := by decide +kernel
private theorem five3372 : run (FastFive.check .five) 3372 4 = true := by decide +kernel
private theorem five3376 : run (FastFive.check .five) 3376 4 = true := by decide +kernel
private theorem five3380 : run (FastFive.check .five) 3380 4 = true := by decide +kernel
private theorem five3384 : run (FastFive.check .five) 3384 4 = true := by decide +kernel
private theorem five3388 : run (FastFive.check .five) 3388 4 = true := by decide +kernel
private theorem five3392 : run (FastFive.check .five) 3392 4 = true := by decide +kernel
private theorem five3396 : run (FastFive.check .five) 3396 4 = true := by decide +kernel
private theorem five3400 : run (FastFive.check .five) 3400 4 = true := by decide +kernel
private theorem five3404 : run (FastFive.check .five) 3404 4 = true := by decide +kernel
private theorem five3408 : run (FastFive.check .five) 3408 4 = true := by decide +kernel
private theorem five3412 : run (FastFive.check .five) 3412 4 = true := by decide +kernel
private theorem five3416 : run (FastFive.check .five) 3416 4 = true := by decide +kernel
private theorem five3420 : run (FastFive.check .five) 3420 4 = true := by decide +kernel
private theorem five3424 : run (FastFive.check .five) 3424 4 = true := by decide +kernel
private theorem five3428 : run (FastFive.check .five) 3428 4 = true := by decide +kernel
private theorem five3432 : run (FastFive.check .five) 3432 4 = true := by decide +kernel
private theorem five3436 : run (FastFive.check .five) 3436 4 = true := by decide +kernel
private theorem five3440 : run (FastFive.check .five) 3440 4 = true := by decide +kernel
private theorem five3444 : run (FastFive.check .five) 3444 4 = true := by decide +kernel
private theorem five3448 : run (FastFive.check .five) 3448 4 = true := by decide +kernel
private theorem five3452 : run (FastFive.check .five) 3452 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 3360 3456 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five3360) (join (sound five3364) (sound five3368))) (join (sound five3372) (join (sound five3376) (sound five3380)))) (join (join (sound five3384) (join (sound five3388) (sound five3392))) (join (sound five3396) (join (sound five3400) (sound five3404))))) (join (join (join (sound five3408) (join (sound five3412) (sound five3416))) (join (sound five3420) (join (sound five3424) (sound five3428)))) (join (join (sound five3432) (join (sound five3436) (sound five3440))) (join (sound five3444) (join (sound five3448) (sound five3452)))))) : Span (FastFive.check .five) 3360 3456) i lo hi
end TuranK4Minus.ShapeChecks7.B35
