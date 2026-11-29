import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B171
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five16416 : run (FastGram.check) 16416 4 = true := by decide +kernel
private theorem five16420 : run (FastGram.check) 16420 4 = true := by decide +kernel
private theorem five16424 : run (FastGram.check) 16424 4 = true := by decide +kernel
private theorem five16428 : run (FastGram.check) 16428 4 = true := by decide +kernel
private theorem five16432 : run (FastGram.check) 16432 4 = true := by decide +kernel
private theorem five16436 : run (FastGram.check) 16436 4 = true := by decide +kernel
private theorem five16440 : run (FastGram.check) 16440 4 = true := by decide +kernel
private theorem five16444 : run (FastGram.check) 16444 4 = true := by decide +kernel
private theorem five16448 : run (FastGram.check) 16448 4 = true := by decide +kernel
private theorem five16452 : run (FastGram.check) 16452 4 = true := by decide +kernel
private theorem five16456 : run (FastGram.check) 16456 4 = true := by decide +kernel
private theorem five16460 : run (FastGram.check) 16460 4 = true := by decide +kernel
private theorem five16464 : run (FastGram.check) 16464 4 = true := by decide +kernel
private theorem five16468 : run (FastGram.check) 16468 4 = true := by decide +kernel
private theorem five16472 : run (FastGram.check) 16472 4 = true := by decide +kernel
private theorem five16476 : run (FastGram.check) 16476 4 = true := by decide +kernel
private theorem five16480 : run (FastGram.check) 16480 4 = true := by decide +kernel
private theorem five16484 : run (FastGram.check) 16484 4 = true := by decide +kernel
private theorem five16488 : run (FastGram.check) 16488 4 = true := by decide +kernel
private theorem five16492 : run (FastGram.check) 16492 4 = true := by decide +kernel
private theorem five16496 : run (FastGram.check) 16496 4 = true := by decide +kernel
private theorem five16500 : run (FastGram.check) 16500 4 = true := by decide +kernel
private theorem five16504 : run (FastGram.check) 16504 4 = true := by decide +kernel
private theorem five16508 : run (FastGram.check) 16508 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 16416 16512 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five16416) (join (sound five16420) (sound five16424))) (join (sound five16428) (join (sound five16432) (sound five16436)))) (join (join (sound five16440) (join (sound five16444) (sound five16448))) (join (sound five16452) (join (sound five16456) (sound five16460))))) (join (join (join (sound five16464) (join (sound five16468) (sound five16472))) (join (sound five16476) (join (sound five16480) (sound five16484)))) (join (join (sound five16488) (join (sound five16492) (sound five16496))) (join (sound five16500) (join (sound five16504) (sound five16508)))))) : Span (FastGram.check) 16416 16512) i lo hi
end TuranK4Minus.ShapeChecks7.B171
