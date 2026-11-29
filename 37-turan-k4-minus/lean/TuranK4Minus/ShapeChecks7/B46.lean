import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B46
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five4416 : run (FastFive.check .five) 4416 4 = true := by decide +kernel
private theorem five4420 : run (FastFive.check .five) 4420 4 = true := by decide +kernel
private theorem five4424 : run (FastFive.check .five) 4424 4 = true := by decide +kernel
private theorem five4428 : run (FastFive.check .five) 4428 4 = true := by decide +kernel
private theorem five4432 : run (FastFive.check .five) 4432 4 = true := by decide +kernel
private theorem five4436 : run (FastFive.check .five) 4436 4 = true := by decide +kernel
private theorem five4440 : run (FastFive.check .five) 4440 4 = true := by decide +kernel
private theorem five4444 : run (FastFive.check .five) 4444 4 = true := by decide +kernel
private theorem five4448 : run (FastFive.check .five) 4448 4 = true := by decide +kernel
private theorem five4452 : run (FastFive.check .five) 4452 4 = true := by decide +kernel
private theorem five4456 : run (FastFive.check .five) 4456 4 = true := by decide +kernel
private theorem five4460 : run (FastFive.check .five) 4460 4 = true := by decide +kernel
private theorem five4464 : run (FastFive.check .five) 4464 4 = true := by decide +kernel
private theorem five4468 : run (FastFive.check .five) 4468 4 = true := by decide +kernel
private theorem five4472 : run (FastFive.check .five) 4472 4 = true := by decide +kernel
private theorem five4476 : run (FastFive.check .five) 4476 4 = true := by decide +kernel
private theorem five4480 : run (FastFive.check .five) 4480 4 = true := by decide +kernel
private theorem five4484 : run (FastFive.check .five) 4484 4 = true := by decide +kernel
private theorem five4488 : run (FastFive.check .five) 4488 4 = true := by decide +kernel
private theorem five4492 : run (FastFive.check .five) 4492 4 = true := by decide +kernel
private theorem five4496 : run (FastFive.check .five) 4496 4 = true := by decide +kernel
private theorem five4500 : run (FastFive.check .five) 4500 4 = true := by decide +kernel
private theorem five4504 : run (FastFive.check .five) 4504 4 = true := by decide +kernel
private theorem five4508 : run (FastFive.check .five) 4508 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 4416 4512 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five4416) (join (sound five4420) (sound five4424))) (join (sound five4428) (join (sound five4432) (sound five4436)))) (join (join (sound five4440) (join (sound five4444) (sound five4448))) (join (sound five4452) (join (sound five4456) (sound five4460))))) (join (join (join (sound five4464) (join (sound five4468) (sound five4472))) (join (sound five4476) (join (sound five4480) (sound five4484)))) (join (join (sound five4488) (join (sound five4492) (sound five4496))) (join (sound five4500) (join (sound five4504) (sound five4508)))))) : Span (FastFive.check .five) 4416 4512) i lo hi
end TuranK4Minus.ShapeChecks7.B46
