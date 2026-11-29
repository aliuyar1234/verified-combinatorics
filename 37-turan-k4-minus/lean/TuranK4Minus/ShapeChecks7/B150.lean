import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B150
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five14400 : run (FastGram.check) 14400 4 = true := by decide +kernel
private theorem five14404 : run (FastGram.check) 14404 4 = true := by decide +kernel
private theorem five14408 : run (FastGram.check) 14408 4 = true := by decide +kernel
private theorem five14412 : run (FastGram.check) 14412 4 = true := by decide +kernel
private theorem five14416 : run (FastGram.check) 14416 4 = true := by decide +kernel
private theorem five14420 : run (FastGram.check) 14420 4 = true := by decide +kernel
private theorem five14424 : run (FastGram.check) 14424 4 = true := by decide +kernel
private theorem five14428 : run (FastGram.check) 14428 4 = true := by decide +kernel
private theorem five14432 : run (FastGram.check) 14432 4 = true := by decide +kernel
private theorem five14436 : run (FastGram.check) 14436 4 = true := by decide +kernel
private theorem five14440 : run (FastGram.check) 14440 4 = true := by decide +kernel
private theorem five14444 : run (FastGram.check) 14444 4 = true := by decide +kernel
private theorem five14448 : run (FastGram.check) 14448 4 = true := by decide +kernel
private theorem five14452 : run (FastGram.check) 14452 4 = true := by decide +kernel
private theorem five14456 : run (FastGram.check) 14456 4 = true := by decide +kernel
private theorem five14460 : run (FastGram.check) 14460 4 = true := by decide +kernel
private theorem five14464 : run (FastGram.check) 14464 4 = true := by decide +kernel
private theorem five14468 : run (FastGram.check) 14468 4 = true := by decide +kernel
private theorem five14472 : run (FastGram.check) 14472 4 = true := by decide +kernel
private theorem five14476 : run (FastGram.check) 14476 4 = true := by decide +kernel
private theorem five14480 : run (FastGram.check) 14480 4 = true := by decide +kernel
private theorem five14484 : run (FastGram.check) 14484 4 = true := by decide +kernel
private theorem five14488 : run (FastGram.check) 14488 4 = true := by decide +kernel
private theorem five14492 : run (FastGram.check) 14492 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 14400 14496 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five14400) (join (sound five14404) (sound five14408))) (join (sound five14412) (join (sound five14416) (sound five14420)))) (join (join (sound five14424) (join (sound five14428) (sound five14432))) (join (sound five14436) (join (sound five14440) (sound five14444))))) (join (join (join (sound five14448) (join (sound five14452) (sound five14456))) (join (sound five14460) (join (sound five14464) (sound five14468)))) (join (join (sound five14472) (join (sound five14476) (sound five14480))) (join (sound five14484) (join (sound five14488) (sound five14492)))))) : Span (FastGram.check) 14400 14496) i lo hi
end TuranK4Minus.ShapeChecks7.B150
