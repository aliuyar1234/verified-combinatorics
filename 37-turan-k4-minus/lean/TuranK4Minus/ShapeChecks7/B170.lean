import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B170
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five16320 : run (FastGram.check) 16320 4 = true := by decide +kernel
private theorem five16324 : run (FastGram.check) 16324 4 = true := by decide +kernel
private theorem five16328 : run (FastGram.check) 16328 4 = true := by decide +kernel
private theorem five16332 : run (FastGram.check) 16332 4 = true := by decide +kernel
private theorem five16336 : run (FastGram.check) 16336 4 = true := by decide +kernel
private theorem five16340 : run (FastGram.check) 16340 4 = true := by decide +kernel
private theorem five16344 : run (FastGram.check) 16344 4 = true := by decide +kernel
private theorem five16348 : run (FastGram.check) 16348 4 = true := by decide +kernel
private theorem five16352 : run (FastGram.check) 16352 4 = true := by decide +kernel
private theorem five16356 : run (FastGram.check) 16356 4 = true := by decide +kernel
private theorem five16360 : run (FastGram.check) 16360 4 = true := by decide +kernel
private theorem five16364 : run (FastGram.check) 16364 4 = true := by decide +kernel
private theorem five16368 : run (FastGram.check) 16368 4 = true := by decide +kernel
private theorem five16372 : run (FastGram.check) 16372 4 = true := by decide +kernel
private theorem five16376 : run (FastGram.check) 16376 4 = true := by decide +kernel
private theorem five16380 : run (FastGram.check) 16380 4 = true := by decide +kernel
private theorem five16384 : run (FastGram.check) 16384 4 = true := by decide +kernel
private theorem five16388 : run (FastGram.check) 16388 4 = true := by decide +kernel
private theorem five16392 : run (FastGram.check) 16392 4 = true := by decide +kernel
private theorem five16396 : run (FastGram.check) 16396 4 = true := by decide +kernel
private theorem five16400 : run (FastGram.check) 16400 4 = true := by decide +kernel
private theorem five16404 : run (FastGram.check) 16404 4 = true := by decide +kernel
private theorem five16408 : run (FastGram.check) 16408 4 = true := by decide +kernel
private theorem five16412 : run (FastGram.check) 16412 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 16320 16416 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five16320) (join (sound five16324) (sound five16328))) (join (sound five16332) (join (sound five16336) (sound five16340)))) (join (join (sound five16344) (join (sound five16348) (sound five16352))) (join (sound five16356) (join (sound five16360) (sound five16364))))) (join (join (join (sound five16368) (join (sound five16372) (sound five16376))) (join (sound five16380) (join (sound five16384) (sound five16388)))) (join (join (sound five16392) (join (sound five16396) (sound five16400))) (join (sound five16404) (join (sound five16408) (sound five16412)))))) : Span (FastGram.check) 16320 16416) i lo hi
end TuranK4Minus.ShapeChecks7.B170
