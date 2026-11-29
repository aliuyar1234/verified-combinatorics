import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B213
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five20448 : run (FastGram.check) 20448 4 = true := by decide +kernel
private theorem five20452 : run (FastGram.check) 20452 4 = true := by decide +kernel
private theorem five20456 : run (FastGram.check) 20456 4 = true := by decide +kernel
private theorem five20460 : run (FastGram.check) 20460 4 = true := by decide +kernel
private theorem five20464 : run (FastGram.check) 20464 4 = true := by decide +kernel
private theorem five20468 : run (FastGram.check) 20468 4 = true := by decide +kernel
private theorem five20472 : run (FastGram.check) 20472 4 = true := by decide +kernel
private theorem five20476 : run (FastGram.check) 20476 4 = true := by decide +kernel
private theorem five20480 : run (FastGram.check) 20480 4 = true := by decide +kernel
private theorem five20484 : run (FastGram.check) 20484 4 = true := by decide +kernel
private theorem five20488 : run (FastGram.check) 20488 4 = true := by decide +kernel
private theorem five20492 : run (FastGram.check) 20492 4 = true := by decide +kernel
private theorem five20496 : run (FastGram.check) 20496 4 = true := by decide +kernel
private theorem five20500 : run (FastGram.check) 20500 4 = true := by decide +kernel
private theorem five20504 : run (FastGram.check) 20504 4 = true := by decide +kernel
private theorem five20508 : run (FastGram.check) 20508 4 = true := by decide +kernel
private theorem five20512 : run (FastGram.check) 20512 4 = true := by decide +kernel
private theorem five20516 : run (FastGram.check) 20516 4 = true := by decide +kernel
private theorem five20520 : run (FastGram.check) 20520 4 = true := by decide +kernel
private theorem five20524 : run (FastGram.check) 20524 4 = true := by decide +kernel
private theorem five20528 : run (FastGram.check) 20528 4 = true := by decide +kernel
private theorem five20532 : run (FastGram.check) 20532 4 = true := by decide +kernel
private theorem five20536 : run (FastGram.check) 20536 4 = true := by decide +kernel
private theorem five20540 : run (FastGram.check) 20540 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 20448 20544 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five20448) (join (sound five20452) (sound five20456))) (join (sound five20460) (join (sound five20464) (sound five20468)))) (join (join (sound five20472) (join (sound five20476) (sound five20480))) (join (sound five20484) (join (sound five20488) (sound five20492))))) (join (join (join (sound five20496) (join (sound five20500) (sound five20504))) (join (sound five20508) (join (sound five20512) (sound five20516)))) (join (join (sound five20520) (join (sound five20524) (sound five20528))) (join (sound five20532) (join (sound five20536) (sound five20540)))))) : Span (FastGram.check) 20448 20544) i lo hi
end TuranK4Minus.ShapeChecks7.B213
