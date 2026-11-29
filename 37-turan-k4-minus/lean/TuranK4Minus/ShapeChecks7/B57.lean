import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B57
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five5472 : run (FastFive.check .five) 5472 4 = true := by decide +kernel
private theorem five5476 : run (FastFive.check .five) 5476 4 = true := by decide +kernel
private theorem five5480 : run (FastFive.check .five) 5480 4 = true := by decide +kernel
private theorem five5484 : run (FastFive.check .five) 5484 4 = true := by decide +kernel
private theorem five5488 : run (FastFive.check .five) 5488 4 = true := by decide +kernel
private theorem five5492 : run (FastFive.check .five) 5492 4 = true := by decide +kernel
private theorem five5496 : run (FastFive.check .five) 5496 4 = true := by decide +kernel
private theorem five5500 : run (FastFive.check .five) 5500 4 = true := by decide +kernel
private theorem five5504 : run (FastFive.check .five) 5504 4 = true := by decide +kernel
private theorem five5508 : run (FastFive.check .five) 5508 4 = true := by decide +kernel
private theorem five5512 : run (FastFive.check .five) 5512 4 = true := by decide +kernel
private theorem five5516 : run (FastFive.check .five) 5516 4 = true := by decide +kernel
private theorem five5520 : run (FastFive.check .five) 5520 4 = true := by decide +kernel
private theorem five5524 : run (FastFive.check .five) 5524 4 = true := by decide +kernel
private theorem five5528 : run (FastFive.check .five) 5528 4 = true := by decide +kernel
private theorem five5532 : run (FastFive.check .five) 5532 4 = true := by decide +kernel
private theorem five5536 : run (FastFive.check .five) 5536 4 = true := by decide +kernel
private theorem five5540 : run (FastFive.check .five) 5540 4 = true := by decide +kernel
private theorem five5544 : run (FastFive.check .five) 5544 4 = true := by decide +kernel
private theorem five5548 : run (FastFive.check .five) 5548 4 = true := by decide +kernel
private theorem five5552 : run (FastFive.check .five) 5552 4 = true := by decide +kernel
private theorem five5556 : run (FastFive.check .five) 5556 4 = true := by decide +kernel
private theorem five5560 : run (FastFive.check .five) 5560 4 = true := by decide +kernel
private theorem five5564 : run (FastFive.check .five) 5564 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 5472 5568 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five5472) (join (sound five5476) (sound five5480))) (join (sound five5484) (join (sound five5488) (sound five5492)))) (join (join (sound five5496) (join (sound five5500) (sound five5504))) (join (sound five5508) (join (sound five5512) (sound five5516))))) (join (join (join (sound five5520) (join (sound five5524) (sound five5528))) (join (sound five5532) (join (sound five5536) (sound five5540)))) (join (join (sound five5544) (join (sound five5548) (sound five5552))) (join (sound five5556) (join (sound five5560) (sound five5564)))))) : Span (FastFive.check .five) 5472 5568) i lo hi
end TuranK4Minus.ShapeChecks7.B57
