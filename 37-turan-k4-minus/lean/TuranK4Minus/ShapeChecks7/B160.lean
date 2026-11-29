import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B160
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five15360 : run (FastGram.check) 15360 4 = true := by decide +kernel
private theorem five15364 : run (FastGram.check) 15364 4 = true := by decide +kernel
private theorem five15368 : run (FastGram.check) 15368 4 = true := by decide +kernel
private theorem five15372 : run (FastGram.check) 15372 4 = true := by decide +kernel
private theorem five15376 : run (FastGram.check) 15376 4 = true := by decide +kernel
private theorem five15380 : run (FastGram.check) 15380 4 = true := by decide +kernel
private theorem five15384 : run (FastGram.check) 15384 4 = true := by decide +kernel
private theorem five15388 : run (FastGram.check) 15388 4 = true := by decide +kernel
private theorem five15392 : run (FastGram.check) 15392 4 = true := by decide +kernel
private theorem five15396 : run (FastGram.check) 15396 4 = true := by decide +kernel
private theorem five15400 : run (FastGram.check) 15400 4 = true := by decide +kernel
private theorem five15404 : run (FastGram.check) 15404 4 = true := by decide +kernel
private theorem five15408 : run (FastGram.check) 15408 4 = true := by decide +kernel
private theorem five15412 : run (FastGram.check) 15412 4 = true := by decide +kernel
private theorem five15416 : run (FastGram.check) 15416 4 = true := by decide +kernel
private theorem five15420 : run (FastGram.check) 15420 4 = true := by decide +kernel
private theorem five15424 : run (FastGram.check) 15424 4 = true := by decide +kernel
private theorem five15428 : run (FastGram.check) 15428 4 = true := by decide +kernel
private theorem five15432 : run (FastGram.check) 15432 4 = true := by decide +kernel
private theorem five15436 : run (FastGram.check) 15436 4 = true := by decide +kernel
private theorem five15440 : run (FastGram.check) 15440 4 = true := by decide +kernel
private theorem five15444 : run (FastGram.check) 15444 4 = true := by decide +kernel
private theorem five15448 : run (FastGram.check) 15448 4 = true := by decide +kernel
private theorem five15452 : run (FastGram.check) 15452 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 15360 15456 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five15360) (join (sound five15364) (sound five15368))) (join (sound five15372) (join (sound five15376) (sound five15380)))) (join (join (sound five15384) (join (sound five15388) (sound five15392))) (join (sound five15396) (join (sound five15400) (sound five15404))))) (join (join (join (sound five15408) (join (sound five15412) (sound five15416))) (join (sound five15420) (join (sound five15424) (sound five15428)))) (join (join (sound five15432) (join (sound five15436) (sound five15440))) (join (sound five15444) (join (sound five15448) (sound five15452)))))) : Span (FastGram.check) 15360 15456) i lo hi
end TuranK4Minus.ShapeChecks7.B160
