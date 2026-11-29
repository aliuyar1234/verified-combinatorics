import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B67
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five6432 : run (FastFive.check .five) 6432 4 = true := by decide +kernel
private theorem five6436 : run (FastFive.check .five) 6436 4 = true := by decide +kernel
private theorem five6440 : run (FastFive.check .five) 6440 4 = true := by decide +kernel
private theorem five6444 : run (FastFive.check .five) 6444 4 = true := by decide +kernel
private theorem five6448 : run (FastFive.check .five) 6448 4 = true := by decide +kernel
private theorem five6452 : run (FastFive.check .five) 6452 4 = true := by decide +kernel
private theorem five6456 : run (FastFive.check .five) 6456 4 = true := by decide +kernel
private theorem five6460 : run (FastFive.check .five) 6460 4 = true := by decide +kernel
private theorem five6464 : run (FastFive.check .five) 6464 4 = true := by decide +kernel
private theorem five6468 : run (FastFive.check .five) 6468 4 = true := by decide +kernel
private theorem five6472 : run (FastFive.check .five) 6472 4 = true := by decide +kernel
private theorem five6476 : run (FastFive.check .five) 6476 4 = true := by decide +kernel
private theorem five6480 : run (FastFive.check .five) 6480 4 = true := by decide +kernel
private theorem five6484 : run (FastFive.check .five) 6484 4 = true := by decide +kernel
private theorem five6488 : run (FastFive.check .five) 6488 4 = true := by decide +kernel
private theorem five6492 : run (FastFive.check .five) 6492 4 = true := by decide +kernel
private theorem five6496 : run (FastFive.check .five) 6496 4 = true := by decide +kernel
private theorem five6500 : run (FastFive.check .five) 6500 4 = true := by decide +kernel
private theorem five6504 : run (FastFive.check .five) 6504 4 = true := by decide +kernel
private theorem five6508 : run (FastFive.check .five) 6508 4 = true := by decide +kernel
private theorem five6512 : run (FastFive.check .five) 6512 4 = true := by decide +kernel
private theorem five6516 : run (FastFive.check .five) 6516 4 = true := by decide +kernel
private theorem five6520 : run (FastFive.check .five) 6520 4 = true := by decide +kernel
private theorem five6524 : run (FastFive.check .five) 6524 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 6432 6528 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five6432) (join (sound five6436) (sound five6440))) (join (sound five6444) (join (sound five6448) (sound five6452)))) (join (join (sound five6456) (join (sound five6460) (sound five6464))) (join (sound five6468) (join (sound five6472) (sound five6476))))) (join (join (join (sound five6480) (join (sound five6484) (sound five6488))) (join (sound five6492) (join (sound five6496) (sound five6500)))) (join (join (sound five6504) (join (sound five6508) (sound five6512))) (join (sound five6516) (join (sound five6520) (sound five6524)))))) : Span (FastFive.check .five) 6432 6528) i lo hi
end TuranK4Minus.ShapeChecks7.B67
