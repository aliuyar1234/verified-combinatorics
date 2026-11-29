import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B118
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five11328 : run (FastGram.check) 11328 4 = true := by decide +kernel
private theorem five11332 : run (FastGram.check) 11332 4 = true := by decide +kernel
private theorem five11336 : run (FastGram.check) 11336 4 = true := by decide +kernel
private theorem five11340 : run (FastGram.check) 11340 4 = true := by decide +kernel
private theorem five11344 : run (FastGram.check) 11344 4 = true := by decide +kernel
private theorem five11348 : run (FastGram.check) 11348 4 = true := by decide +kernel
private theorem five11352 : run (FastGram.check) 11352 4 = true := by decide +kernel
private theorem five11356 : run (FastGram.check) 11356 4 = true := by decide +kernel
private theorem five11360 : run (FastGram.check) 11360 4 = true := by decide +kernel
private theorem five11364 : run (FastGram.check) 11364 4 = true := by decide +kernel
private theorem five11368 : run (FastGram.check) 11368 4 = true := by decide +kernel
private theorem five11372 : run (FastGram.check) 11372 4 = true := by decide +kernel
private theorem five11376 : run (FastGram.check) 11376 4 = true := by decide +kernel
private theorem five11380 : run (FastGram.check) 11380 4 = true := by decide +kernel
private theorem five11384 : run (FastGram.check) 11384 4 = true := by decide +kernel
private theorem five11388 : run (FastGram.check) 11388 4 = true := by decide +kernel
private theorem five11392 : run (FastGram.check) 11392 4 = true := by decide +kernel
private theorem five11396 : run (FastGram.check) 11396 4 = true := by decide +kernel
private theorem five11400 : run (FastGram.check) 11400 4 = true := by decide +kernel
private theorem five11404 : run (FastGram.check) 11404 4 = true := by decide +kernel
private theorem five11408 : run (FastGram.check) 11408 4 = true := by decide +kernel
private theorem five11412 : run (FastGram.check) 11412 4 = true := by decide +kernel
private theorem five11416 : run (FastGram.check) 11416 4 = true := by decide +kernel
private theorem five11420 : run (FastGram.check) 11420 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 11328 11424 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five11328) (join (sound five11332) (sound five11336))) (join (sound five11340) (join (sound five11344) (sound five11348)))) (join (join (sound five11352) (join (sound five11356) (sound five11360))) (join (sound five11364) (join (sound five11368) (sound five11372))))) (join (join (join (sound five11376) (join (sound five11380) (sound five11384))) (join (sound five11388) (join (sound five11392) (sound five11396)))) (join (join (sound five11400) (join (sound five11404) (sound five11408))) (join (sound five11412) (join (sound five11416) (sound five11420)))))) : Span (FastGram.check) 11328 11424) i lo hi
end TuranK4Minus.ShapeChecks7.B118
