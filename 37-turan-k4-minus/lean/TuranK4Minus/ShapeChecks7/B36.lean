import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B36
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five3456 : run (FastFive.check .five) 3456 4 = true := by decide +kernel
private theorem five3460 : run (FastFive.check .five) 3460 4 = true := by decide +kernel
private theorem five3464 : run (FastFive.check .five) 3464 4 = true := by decide +kernel
private theorem five3468 : run (FastFive.check .five) 3468 4 = true := by decide +kernel
private theorem five3472 : run (FastFive.check .five) 3472 4 = true := by decide +kernel
private theorem five3476 : run (FastFive.check .five) 3476 4 = true := by decide +kernel
private theorem five3480 : run (FastFive.check .five) 3480 4 = true := by decide +kernel
private theorem five3484 : run (FastFive.check .five) 3484 4 = true := by decide +kernel
private theorem five3488 : run (FastFive.check .five) 3488 4 = true := by decide +kernel
private theorem five3492 : run (FastFive.check .five) 3492 4 = true := by decide +kernel
private theorem five3496 : run (FastFive.check .five) 3496 4 = true := by decide +kernel
private theorem five3500 : run (FastFive.check .five) 3500 4 = true := by decide +kernel
private theorem five3504 : run (FastFive.check .five) 3504 4 = true := by decide +kernel
private theorem five3508 : run (FastFive.check .five) 3508 4 = true := by decide +kernel
private theorem five3512 : run (FastFive.check .five) 3512 4 = true := by decide +kernel
private theorem five3516 : run (FastFive.check .five) 3516 4 = true := by decide +kernel
private theorem five3520 : run (FastFive.check .five) 3520 4 = true := by decide +kernel
private theorem five3524 : run (FastFive.check .five) 3524 4 = true := by decide +kernel
private theorem five3528 : run (FastFive.check .five) 3528 4 = true := by decide +kernel
private theorem five3532 : run (FastFive.check .five) 3532 4 = true := by decide +kernel
private theorem five3536 : run (FastFive.check .five) 3536 4 = true := by decide +kernel
private theorem five3540 : run (FastFive.check .five) 3540 4 = true := by decide +kernel
private theorem five3544 : run (FastFive.check .five) 3544 4 = true := by decide +kernel
private theorem five3548 : run (FastFive.check .five) 3548 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 3456 3552 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five3456) (join (sound five3460) (sound five3464))) (join (sound five3468) (join (sound five3472) (sound five3476)))) (join (join (sound five3480) (join (sound five3484) (sound five3488))) (join (sound five3492) (join (sound five3496) (sound five3500))))) (join (join (join (sound five3504) (join (sound five3508) (sound five3512))) (join (sound five3516) (join (sound five3520) (sound five3524)))) (join (join (sound five3528) (join (sound five3532) (sound five3536))) (join (sound five3540) (join (sound five3544) (sound five3548)))))) : Span (FastFive.check .five) 3456 3552) i lo hi
end TuranK4Minus.ShapeChecks7.B36
