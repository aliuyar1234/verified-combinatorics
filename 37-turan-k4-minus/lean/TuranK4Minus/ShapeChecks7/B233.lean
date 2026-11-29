import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B233
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five22368 : run (FastGram.check) 22368 4 = true := by decide +kernel
private theorem five22372 : run (FastGram.check) 22372 4 = true := by decide +kernel
private theorem five22376 : run (FastGram.check) 22376 4 = true := by decide +kernel
private theorem five22380 : run (FastGram.check) 22380 4 = true := by decide +kernel
private theorem five22384 : run (FastGram.check) 22384 4 = true := by decide +kernel
private theorem five22388 : run (FastGram.check) 22388 4 = true := by decide +kernel
private theorem five22392 : run (FastGram.check) 22392 4 = true := by decide +kernel
private theorem five22396 : run (FastGram.check) 22396 4 = true := by decide +kernel
private theorem five22400 : run (FastGram.check) 22400 4 = true := by decide +kernel
private theorem five22404 : run (FastGram.check) 22404 4 = true := by decide +kernel
private theorem five22408 : run (FastGram.check) 22408 4 = true := by decide +kernel
private theorem five22412 : run (FastGram.check) 22412 4 = true := by decide +kernel
private theorem five22416 : run (FastGram.check) 22416 4 = true := by decide +kernel
private theorem five22420 : run (FastGram.check) 22420 4 = true := by decide +kernel
private theorem five22424 : run (FastGram.check) 22424 4 = true := by decide +kernel
private theorem five22428 : run (FastGram.check) 22428 4 = true := by decide +kernel
private theorem five22432 : run (FastGram.check) 22432 4 = true := by decide +kernel
private theorem five22436 : run (FastGram.check) 22436 4 = true := by decide +kernel
private theorem five22440 : run (FastGram.check) 22440 4 = true := by decide +kernel
private theorem five22444 : run (FastGram.check) 22444 4 = true := by decide +kernel
private theorem five22448 : run (FastGram.check) 22448 4 = true := by decide +kernel
private theorem five22452 : run (FastGram.check) 22452 4 = true := by decide +kernel
private theorem five22456 : run (FastGram.check) 22456 4 = true := by decide +kernel
private theorem five22460 : run (FastGram.check) 22460 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 22368 22464 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five22368) (join (sound five22372) (sound five22376))) (join (sound five22380) (join (sound five22384) (sound five22388)))) (join (join (sound five22392) (join (sound five22396) (sound five22400))) (join (sound five22404) (join (sound five22408) (sound five22412))))) (join (join (join (sound five22416) (join (sound five22420) (sound five22424))) (join (sound five22428) (join (sound five22432) (sound five22436)))) (join (join (sound five22440) (join (sound five22444) (sound five22448))) (join (sound five22452) (join (sound five22456) (sound five22460)))))) : Span (FastGram.check) 22368 22464) i lo hi
end TuranK4Minus.ShapeChecks7.B233
