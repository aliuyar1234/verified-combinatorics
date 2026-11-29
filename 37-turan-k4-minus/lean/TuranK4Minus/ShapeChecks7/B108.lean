import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B108
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five10368 : run (FastGram.check) 10368 4 = true := by decide +kernel
private theorem five10372 : run (FastGram.check) 10372 4 = true := by decide +kernel
private theorem five10376 : run (FastGram.check) 10376 4 = true := by decide +kernel
private theorem five10380 : run (FastGram.check) 10380 4 = true := by decide +kernel
private theorem five10384 : run (FastGram.check) 10384 4 = true := by decide +kernel
private theorem five10388 : run (FastGram.check) 10388 4 = true := by decide +kernel
private theorem five10392 : run (FastGram.check) 10392 4 = true := by decide +kernel
private theorem five10396 : run (FastGram.check) 10396 4 = true := by decide +kernel
private theorem five10400 : run (FastGram.check) 10400 4 = true := by decide +kernel
private theorem five10404 : run (FastGram.check) 10404 4 = true := by decide +kernel
private theorem five10408 : run (FastGram.check) 10408 4 = true := by decide +kernel
private theorem five10412 : run (FastGram.check) 10412 4 = true := by decide +kernel
private theorem five10416 : run (FastGram.check) 10416 4 = true := by decide +kernel
private theorem five10420 : run (FastGram.check) 10420 4 = true := by decide +kernel
private theorem five10424 : run (FastGram.check) 10424 4 = true := by decide +kernel
private theorem five10428 : run (FastGram.check) 10428 4 = true := by decide +kernel
private theorem five10432 : run (FastGram.check) 10432 4 = true := by decide +kernel
private theorem five10436 : run (FastGram.check) 10436 4 = true := by decide +kernel
private theorem five10440 : run (FastGram.check) 10440 4 = true := by decide +kernel
private theorem five10444 : run (FastGram.check) 10444 4 = true := by decide +kernel
private theorem five10448 : run (FastGram.check) 10448 4 = true := by decide +kernel
private theorem five10452 : run (FastGram.check) 10452 4 = true := by decide +kernel
private theorem five10456 : run (FastGram.check) 10456 4 = true := by decide +kernel
private theorem five10460 : run (FastGram.check) 10460 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 10368 10464 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five10368) (join (sound five10372) (sound five10376))) (join (sound five10380) (join (sound five10384) (sound five10388)))) (join (join (sound five10392) (join (sound five10396) (sound five10400))) (join (sound five10404) (join (sound five10408) (sound five10412))))) (join (join (join (sound five10416) (join (sound five10420) (sound five10424))) (join (sound five10428) (join (sound five10432) (sound five10436)))) (join (join (sound five10440) (join (sound five10444) (sound five10448))) (join (sound five10452) (join (sound five10456) (sound five10460)))))) : Span (FastGram.check) 10368 10464) i lo hi
end TuranK4Minus.ShapeChecks7.B108
