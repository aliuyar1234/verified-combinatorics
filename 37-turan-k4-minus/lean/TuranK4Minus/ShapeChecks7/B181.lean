import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B181
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five17376 : run (FastGram.check) 17376 4 = true := by decide +kernel
private theorem five17380 : run (FastGram.check) 17380 4 = true := by decide +kernel
private theorem five17384 : run (FastGram.check) 17384 4 = true := by decide +kernel
private theorem five17388 : run (FastGram.check) 17388 4 = true := by decide +kernel
private theorem five17392 : run (FastGram.check) 17392 4 = true := by decide +kernel
private theorem five17396 : run (FastGram.check) 17396 4 = true := by decide +kernel
private theorem five17400 : run (FastGram.check) 17400 4 = true := by decide +kernel
private theorem five17404 : run (FastGram.check) 17404 4 = true := by decide +kernel
private theorem five17408 : run (FastGram.check) 17408 4 = true := by decide +kernel
private theorem five17412 : run (FastGram.check) 17412 4 = true := by decide +kernel
private theorem five17416 : run (FastGram.check) 17416 4 = true := by decide +kernel
private theorem five17420 : run (FastGram.check) 17420 4 = true := by decide +kernel
private theorem five17424 : run (FastGram.check) 17424 4 = true := by decide +kernel
private theorem five17428 : run (FastGram.check) 17428 4 = true := by decide +kernel
private theorem five17432 : run (FastGram.check) 17432 4 = true := by decide +kernel
private theorem five17436 : run (FastGram.check) 17436 4 = true := by decide +kernel
private theorem five17440 : run (FastGram.check) 17440 4 = true := by decide +kernel
private theorem five17444 : run (FastGram.check) 17444 4 = true := by decide +kernel
private theorem five17448 : run (FastGram.check) 17448 4 = true := by decide +kernel
private theorem five17452 : run (FastGram.check) 17452 4 = true := by decide +kernel
private theorem five17456 : run (FastGram.check) 17456 4 = true := by decide +kernel
private theorem five17460 : run (FastGram.check) 17460 4 = true := by decide +kernel
private theorem five17464 : run (FastGram.check) 17464 4 = true := by decide +kernel
private theorem five17468 : run (FastGram.check) 17468 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 17376 17472 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five17376) (join (sound five17380) (sound five17384))) (join (sound five17388) (join (sound five17392) (sound five17396)))) (join (join (sound five17400) (join (sound five17404) (sound five17408))) (join (sound five17412) (join (sound five17416) (sound five17420))))) (join (join (join (sound five17424) (join (sound five17428) (sound five17432))) (join (sound five17436) (join (sound five17440) (sound five17444)))) (join (join (sound five17448) (join (sound five17452) (sound five17456))) (join (sound five17460) (join (sound five17464) (sound five17468)))))) : Span (FastGram.check) 17376 17472) i lo hi
end TuranK4Minus.ShapeChecks7.B181
