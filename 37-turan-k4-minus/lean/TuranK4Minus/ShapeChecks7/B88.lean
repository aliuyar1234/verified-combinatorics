import TuranK4Minus.FastFive
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B88
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five8448 : run (FastFive.check .five) 8448 4 = true := by decide +kernel
private theorem five8452 : run (FastFive.check .five) 8452 4 = true := by decide +kernel
private theorem five8456 : run (FastFive.check .five) 8456 4 = true := by decide +kernel
private theorem five8460 : run (FastFive.check .five) 8460 4 = true := by decide +kernel
private theorem five8464 : run (FastFive.check .five) 8464 4 = true := by decide +kernel
private theorem five8468 : run (FastFive.check .five) 8468 4 = true := by decide +kernel
private theorem five8472 : run (FastFive.check .five) 8472 4 = true := by decide +kernel
private theorem five8476 : run (FastFive.check .five) 8476 4 = true := by decide +kernel
private theorem five8480 : run (FastFive.check .five) 8480 4 = true := by decide +kernel
private theorem five8484 : run (FastFive.check .five) 8484 4 = true := by decide +kernel
private theorem five8488 : run (FastFive.check .five) 8488 4 = true := by decide +kernel
private theorem five8492 : run (FastFive.check .five) 8492 4 = true := by decide +kernel
private theorem five8496 : run (FastFive.check .five) 8496 4 = true := by decide +kernel
private theorem five8500 : run (FastFive.check .five) 8500 4 = true := by decide +kernel
private theorem five8504 : run (FastFive.check .five) 8504 4 = true := by decide +kernel
private theorem five8508 : run (FastFive.check .five) 8508 4 = true := by decide +kernel
private theorem five8512 : run (FastFive.check .five) 8512 4 = true := by decide +kernel
private theorem five8516 : run (FastFive.check .five) 8516 4 = true := by decide +kernel
private theorem five8520 : run (FastFive.check .five) 8520 4 = true := by decide +kernel
private theorem five8524 : run (FastFive.check .five) 8524 4 = true := by decide +kernel
private theorem five8528 : run (FastFive.check .five) 8528 4 = true := by decide +kernel
private theorem five8532 : run (FastFive.check .five) 8532 4 = true := by decide +kernel
private theorem five8536 : run (FastFive.check .five) 8536 4 = true := by decide +kernel
private theorem five8540 : run (FastFive.check .five) 8540 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 8448 8544 := by
  intro i lo hi
  rw [← FastFive.check_eq]
  exact ((join (join (join (join (sound five8448) (join (sound five8452) (sound five8456))) (join (sound five8460) (join (sound five8464) (sound five8468)))) (join (join (sound five8472) (join (sound five8476) (sound five8480))) (join (sound five8484) (join (sound five8488) (sound five8492))))) (join (join (join (sound five8496) (join (sound five8500) (sound five8504))) (join (sound five8508) (join (sound five8512) (sound five8516)))) (join (join (sound five8520) (join (sound five8524) (sound five8528))) (join (sound five8532) (join (sound five8536) (sound five8540)))))) : Span (FastFive.check .five) 8448 8544) i lo hi
end TuranK4Minus.ShapeChecks7.B88
