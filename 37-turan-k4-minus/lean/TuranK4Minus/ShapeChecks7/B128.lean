import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B128
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five12288 : run (FastGram.check) 12288 4 = true := by decide +kernel
private theorem five12292 : run (FastGram.check) 12292 4 = true := by decide +kernel
private theorem five12296 : run (FastGram.check) 12296 4 = true := by decide +kernel
private theorem five12300 : run (FastGram.check) 12300 4 = true := by decide +kernel
private theorem five12304 : run (FastGram.check) 12304 4 = true := by decide +kernel
private theorem five12308 : run (FastGram.check) 12308 4 = true := by decide +kernel
private theorem five12312 : run (FastGram.check) 12312 4 = true := by decide +kernel
private theorem five12316 : run (FastGram.check) 12316 4 = true := by decide +kernel
private theorem five12320 : run (FastGram.check) 12320 4 = true := by decide +kernel
private theorem five12324 : run (FastGram.check) 12324 4 = true := by decide +kernel
private theorem five12328 : run (FastGram.check) 12328 4 = true := by decide +kernel
private theorem five12332 : run (FastGram.check) 12332 4 = true := by decide +kernel
private theorem five12336 : run (FastGram.check) 12336 4 = true := by decide +kernel
private theorem five12340 : run (FastGram.check) 12340 4 = true := by decide +kernel
private theorem five12344 : run (FastGram.check) 12344 4 = true := by decide +kernel
private theorem five12348 : run (FastGram.check) 12348 4 = true := by decide +kernel
private theorem five12352 : run (FastGram.check) 12352 4 = true := by decide +kernel
private theorem five12356 : run (FastGram.check) 12356 4 = true := by decide +kernel
private theorem five12360 : run (FastGram.check) 12360 4 = true := by decide +kernel
private theorem five12364 : run (FastGram.check) 12364 4 = true := by decide +kernel
private theorem five12368 : run (FastGram.check) 12368 4 = true := by decide +kernel
private theorem five12372 : run (FastGram.check) 12372 4 = true := by decide +kernel
private theorem five12376 : run (FastGram.check) 12376 4 = true := by decide +kernel
private theorem five12380 : run (FastGram.check) 12380 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 12288 12384 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five12288) (join (sound five12292) (sound five12296))) (join (sound five12300) (join (sound five12304) (sound five12308)))) (join (join (sound five12312) (join (sound five12316) (sound five12320))) (join (sound five12324) (join (sound five12328) (sound five12332))))) (join (join (join (sound five12336) (join (sound five12340) (sound five12344))) (join (sound five12348) (join (sound five12352) (sound five12356)))) (join (join (sound five12360) (join (sound five12364) (sound five12368))) (join (sound five12372) (join (sound five12376) (sound five12380)))))) : Span (FastGram.check) 12288 12384) i lo hi
end TuranK4Minus.ShapeChecks7.B128
