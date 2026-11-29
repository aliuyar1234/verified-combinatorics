import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B129
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five12384 : run (FastGram.check) 12384 4 = true := by decide +kernel
private theorem five12388 : run (FastGram.check) 12388 4 = true := by decide +kernel
private theorem five12392 : run (FastGram.check) 12392 4 = true := by decide +kernel
private theorem five12396 : run (FastGram.check) 12396 4 = true := by decide +kernel
private theorem five12400 : run (FastGram.check) 12400 4 = true := by decide +kernel
private theorem five12404 : run (FastGram.check) 12404 4 = true := by decide +kernel
private theorem five12408 : run (FastGram.check) 12408 4 = true := by decide +kernel
private theorem five12412 : run (FastGram.check) 12412 4 = true := by decide +kernel
private theorem five12416 : run (FastGram.check) 12416 4 = true := by decide +kernel
private theorem five12420 : run (FastGram.check) 12420 4 = true := by decide +kernel
private theorem five12424 : run (FastGram.check) 12424 4 = true := by decide +kernel
private theorem five12428 : run (FastGram.check) 12428 4 = true := by decide +kernel
private theorem five12432 : run (FastGram.check) 12432 4 = true := by decide +kernel
private theorem five12436 : run (FastGram.check) 12436 4 = true := by decide +kernel
private theorem five12440 : run (FastGram.check) 12440 4 = true := by decide +kernel
private theorem five12444 : run (FastGram.check) 12444 4 = true := by decide +kernel
private theorem five12448 : run (FastGram.check) 12448 4 = true := by decide +kernel
private theorem five12452 : run (FastGram.check) 12452 4 = true := by decide +kernel
private theorem five12456 : run (FastGram.check) 12456 4 = true := by decide +kernel
private theorem five12460 : run (FastGram.check) 12460 4 = true := by decide +kernel
private theorem five12464 : run (FastGram.check) 12464 4 = true := by decide +kernel
private theorem five12468 : run (FastGram.check) 12468 4 = true := by decide +kernel
private theorem five12472 : run (FastGram.check) 12472 4 = true := by decide +kernel
private theorem five12476 : run (FastGram.check) 12476 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 12384 12480 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five12384) (join (sound five12388) (sound five12392))) (join (sound five12396) (join (sound five12400) (sound five12404)))) (join (join (sound five12408) (join (sound five12412) (sound five12416))) (join (sound five12420) (join (sound five12424) (sound five12428))))) (join (join (join (sound five12432) (join (sound five12436) (sound five12440))) (join (sound five12444) (join (sound five12448) (sound five12452)))) (join (join (sound five12456) (join (sound five12460) (sound five12464))) (join (sound five12468) (join (sound five12472) (sound five12476)))))) : Span (FastGram.check) 12384 12480) i lo hi
end TuranK4Minus.ShapeChecks7.B129
