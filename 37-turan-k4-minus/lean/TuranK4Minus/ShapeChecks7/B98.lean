import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B98
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five9408 : run (FastFive.check .five) 9408 4 = true := by decide +kernel
private theorem five9412 : run (FastFive.check .five) 9412 4 = true := by decide +kernel
private theorem five9416 : run (FastFive.check .five) 9416 4 = true := by decide +kernel
private theorem five9420 : run (FastFive.check .five) 9420 4 = true := by decide +kernel
private theorem five9424 : run (FastFive.check .five) 9424 4 = true := by decide +kernel
private theorem five9428 : run (FastFive.check .five) 9428 4 = true := by decide +kernel
private theorem five9432 : run (FastFive.check .five) 9432 4 = true := by decide +kernel
private theorem five9436 : run (FastFive.check .five) 9436 4 = true := by decide +kernel
private theorem five9440 : run (FastFive.check .five) 9440 4 = true := by decide +kernel
private theorem five9444 : run (FastFive.check .five) 9444 4 = true := by decide +kernel
private theorem five9448 : run (FastFive.check .five) 9448 4 = true := by decide +kernel
private theorem five9452 : run (FastFive.check .five) 9452 4 = true := by decide +kernel
private theorem five9456 : run (FastFive.check .five) 9456 4 = true := by decide +kernel
private theorem five9460 : run (FastFive.check .five) 9460 4 = true := by decide +kernel
private theorem five9464 : run (FastFive.check .five) 9464 4 = true := by decide +kernel
private theorem five9468 : run (FastFive.check .five) 9468 4 = true := by decide +kernel
private theorem five9472 : run (FastFive.check .five) 9472 4 = true := by decide +kernel
private theorem five9476 : run (FastFive.check .five) 9476 4 = true := by decide +kernel
private theorem five9480 : run (FastFive.check .five) 9480 4 = true := by decide +kernel
private theorem five9484 : run (FastFive.check .five) 9484 4 = true := by decide +kernel
private theorem five9488 : run (FastFive.check .five) 9488 4 = true := by decide +kernel
private theorem five9492 : run (FastFive.check .five) 9492 4 = true := by decide +kernel
private theorem five9496 : run (FastFive.check .five) 9496 4 = true := by decide +kernel
private theorem five9500 : run (FastFive.check .five) 9500 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 9408 9504 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five9408) (join (sound five9412) (sound five9416))) (join (sound five9420) (join (sound five9424) (sound five9428)))) (join (join (sound five9432) (join (sound five9436) (sound five9440))) (join (sound five9444) (join (sound five9448) (sound five9452))))) (join (join (join (sound five9456) (join (sound five9460) (sound five9464))) (join (sound five9468) (join (sound five9472) (sound five9476)))) (join (join (sound five9480) (join (sound five9484) (sound five9488))) (join (sound five9492) (join (sound five9496) (sound five9500)))))) : Span (FastFive.check .five) 9408 9504) i lo hi
end TuranK4Minus.ShapeChecks7.B98
