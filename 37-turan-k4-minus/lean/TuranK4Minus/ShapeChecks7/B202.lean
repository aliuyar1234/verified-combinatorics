import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B202
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five19392 : run (FastGram.check) 19392 4 = true := by decide +kernel
private theorem five19396 : run (FastGram.check) 19396 4 = true := by decide +kernel
private theorem five19400 : run (FastGram.check) 19400 4 = true := by decide +kernel
private theorem five19404 : run (FastGram.check) 19404 4 = true := by decide +kernel
private theorem five19408 : run (FastGram.check) 19408 4 = true := by decide +kernel
private theorem five19412 : run (FastGram.check) 19412 4 = true := by decide +kernel
private theorem five19416 : run (FastGram.check) 19416 4 = true := by decide +kernel
private theorem five19420 : run (FastGram.check) 19420 4 = true := by decide +kernel
private theorem five19424 : run (FastGram.check) 19424 4 = true := by decide +kernel
private theorem five19428 : run (FastGram.check) 19428 4 = true := by decide +kernel
private theorem five19432 : run (FastGram.check) 19432 4 = true := by decide +kernel
private theorem five19436 : run (FastGram.check) 19436 4 = true := by decide +kernel
private theorem five19440 : run (FastGram.check) 19440 4 = true := by decide +kernel
private theorem five19444 : run (FastGram.check) 19444 4 = true := by decide +kernel
private theorem five19448 : run (FastGram.check) 19448 4 = true := by decide +kernel
private theorem five19452 : run (FastGram.check) 19452 4 = true := by decide +kernel
private theorem five19456 : run (FastGram.check) 19456 4 = true := by decide +kernel
private theorem five19460 : run (FastGram.check) 19460 4 = true := by decide +kernel
private theorem five19464 : run (FastGram.check) 19464 4 = true := by decide +kernel
private theorem five19468 : run (FastGram.check) 19468 4 = true := by decide +kernel
private theorem five19472 : run (FastGram.check) 19472 4 = true := by decide +kernel
private theorem five19476 : run (FastGram.check) 19476 4 = true := by decide +kernel
private theorem five19480 : run (FastGram.check) 19480 4 = true := by decide +kernel
private theorem five19484 : run (FastGram.check) 19484 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 19392 19488 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five19392) (join (sound five19396) (sound five19400))) (join (sound five19404) (join (sound five19408) (sound five19412)))) (join (join (sound five19416) (join (sound five19420) (sound five19424))) (join (sound five19428) (join (sound five19432) (sound five19436))))) (join (join (join (sound five19440) (join (sound five19444) (sound five19448))) (join (sound five19452) (join (sound five19456) (sound five19460)))) (join (join (sound five19464) (join (sound five19468) (sound five19472))) (join (sound five19476) (join (sound five19480) (sound five19484)))))) : Span (FastGram.check) 19392 19488) i lo hi
end TuranK4Minus.ShapeChecks7.B202
