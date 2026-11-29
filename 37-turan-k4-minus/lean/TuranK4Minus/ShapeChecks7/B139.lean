import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B139
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five13344 : run (FastGram.check) 13344 4 = true := by decide +kernel
private theorem five13348 : run (FastGram.check) 13348 4 = true := by decide +kernel
private theorem five13352 : run (FastGram.check) 13352 4 = true := by decide +kernel
private theorem five13356 : run (FastGram.check) 13356 4 = true := by decide +kernel
private theorem five13360 : run (FastGram.check) 13360 4 = true := by decide +kernel
private theorem five13364 : run (FastGram.check) 13364 4 = true := by decide +kernel
private theorem five13368 : run (FastGram.check) 13368 4 = true := by decide +kernel
private theorem five13372 : run (FastGram.check) 13372 4 = true := by decide +kernel
private theorem five13376 : run (FastGram.check) 13376 4 = true := by decide +kernel
private theorem five13380 : run (FastGram.check) 13380 4 = true := by decide +kernel
private theorem five13384 : run (FastGram.check) 13384 4 = true := by decide +kernel
private theorem five13388 : run (FastGram.check) 13388 4 = true := by decide +kernel
private theorem five13392 : run (FastGram.check) 13392 4 = true := by decide +kernel
private theorem five13396 : run (FastGram.check) 13396 4 = true := by decide +kernel
private theorem five13400 : run (FastGram.check) 13400 4 = true := by decide +kernel
private theorem five13404 : run (FastGram.check) 13404 4 = true := by decide +kernel
private theorem five13408 : run (FastGram.check) 13408 4 = true := by decide +kernel
private theorem five13412 : run (FastGram.check) 13412 4 = true := by decide +kernel
private theorem five13416 : run (FastGram.check) 13416 4 = true := by decide +kernel
private theorem five13420 : run (FastGram.check) 13420 4 = true := by decide +kernel
private theorem five13424 : run (FastGram.check) 13424 4 = true := by decide +kernel
private theorem five13428 : run (FastGram.check) 13428 4 = true := by decide +kernel
private theorem five13432 : run (FastGram.check) 13432 4 = true := by decide +kernel
private theorem five13436 : run (FastGram.check) 13436 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 13344 13440 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five13344) (join (sound five13348) (sound five13352))) (join (sound five13356) (join (sound five13360) (sound five13364)))) (join (join (sound five13368) (join (sound five13372) (sound five13376))) (join (sound five13380) (join (sound five13384) (sound five13388))))) (join (join (join (sound five13392) (join (sound five13396) (sound five13400))) (join (sound five13404) (join (sound five13408) (sound five13412)))) (join (join (sound five13416) (join (sound five13420) (sound five13424))) (join (sound five13428) (join (sound five13432) (sound five13436)))))) : Span (FastGram.check) 13344 13440) i lo hi
end TuranK4Minus.ShapeChecks7.B139
