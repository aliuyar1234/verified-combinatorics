import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B182
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five17472 : run (FastGram.check) 17472 4 = true := by decide +kernel
private theorem five17476 : run (FastGram.check) 17476 4 = true := by decide +kernel
private theorem five17480 : run (FastGram.check) 17480 4 = true := by decide +kernel
private theorem five17484 : run (FastGram.check) 17484 4 = true := by decide +kernel
private theorem five17488 : run (FastGram.check) 17488 4 = true := by decide +kernel
private theorem five17492 : run (FastGram.check) 17492 4 = true := by decide +kernel
private theorem five17496 : run (FastGram.check) 17496 4 = true := by decide +kernel
private theorem five17500 : run (FastGram.check) 17500 4 = true := by decide +kernel
private theorem five17504 : run (FastGram.check) 17504 4 = true := by decide +kernel
private theorem five17508 : run (FastGram.check) 17508 4 = true := by decide +kernel
private theorem five17512 : run (FastGram.check) 17512 4 = true := by decide +kernel
private theorem five17516 : run (FastGram.check) 17516 4 = true := by decide +kernel
private theorem five17520 : run (FastGram.check) 17520 4 = true := by decide +kernel
private theorem five17524 : run (FastGram.check) 17524 4 = true := by decide +kernel
private theorem five17528 : run (FastGram.check) 17528 4 = true := by decide +kernel
private theorem five17532 : run (FastGram.check) 17532 4 = true := by decide +kernel
private theorem five17536 : run (FastGram.check) 17536 4 = true := by decide +kernel
private theorem five17540 : run (FastGram.check) 17540 4 = true := by decide +kernel
private theorem five17544 : run (FastGram.check) 17544 4 = true := by decide +kernel
private theorem five17548 : run (FastGram.check) 17548 4 = true := by decide +kernel
private theorem five17552 : run (FastGram.check) 17552 4 = true := by decide +kernel
private theorem five17556 : run (FastGram.check) 17556 4 = true := by decide +kernel
private theorem five17560 : run (FastGram.check) 17560 4 = true := by decide +kernel
private theorem five17564 : run (FastGram.check) 17564 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 17472 17568 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five17472) (join (sound five17476) (sound five17480))) (join (sound five17484) (join (sound five17488) (sound five17492)))) (join (join (sound five17496) (join (sound five17500) (sound five17504))) (join (sound five17508) (join (sound five17512) (sound five17516))))) (join (join (join (sound five17520) (join (sound five17524) (sound five17528))) (join (sound five17532) (join (sound five17536) (sound five17540)))) (join (join (sound five17544) (join (sound five17548) (sound five17552))) (join (sound five17556) (join (sound five17560) (sound five17564)))))) : Span (FastGram.check) 17472 17568) i lo hi
end TuranK4Minus.ShapeChecks7.B182
