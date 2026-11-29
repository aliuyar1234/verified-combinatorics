import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B106
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five10176 : run (FastGram.check) 10176 4 = true := by decide +kernel
private theorem five10180 : run (FastGram.check) 10180 4 = true := by decide +kernel
private theorem five10184 : run (FastGram.check) 10184 4 = true := by decide +kernel
private theorem five10188 : run (FastGram.check) 10188 4 = true := by decide +kernel
private theorem five10192 : run (FastGram.check) 10192 4 = true := by decide +kernel
private theorem five10196 : run (FastGram.check) 10196 4 = true := by decide +kernel
private theorem five10200 : run (FastGram.check) 10200 4 = true := by decide +kernel
private theorem five10204 : run (FastGram.check) 10204 4 = true := by decide +kernel
private theorem five10208 : run (FastGram.check) 10208 4 = true := by decide +kernel
private theorem five10212 : run (FastGram.check) 10212 4 = true := by decide +kernel
private theorem five10216 : run (FastGram.check) 10216 4 = true := by decide +kernel
private theorem five10220 : run (FastGram.check) 10220 4 = true := by decide +kernel
private theorem five10224 : run (FastGram.check) 10224 4 = true := by decide +kernel
private theorem five10228 : run (FastGram.check) 10228 4 = true := by decide +kernel
private theorem five10232 : run (FastGram.check) 10232 4 = true := by decide +kernel
private theorem five10236 : run (FastGram.check) 10236 4 = true := by decide +kernel
private theorem five10240 : run (FastGram.check) 10240 4 = true := by decide +kernel
private theorem five10244 : run (FastGram.check) 10244 4 = true := by decide +kernel
private theorem five10248 : run (FastGram.check) 10248 4 = true := by decide +kernel
private theorem five10252 : run (FastGram.check) 10252 4 = true := by decide +kernel
private theorem five10256 : run (FastGram.check) 10256 4 = true := by decide +kernel
private theorem five10260 : run (FastGram.check) 10260 4 = true := by decide +kernel
private theorem five10264 : run (FastGram.check) 10264 4 = true := by decide +kernel
private theorem five10268 : run (FastGram.check) 10268 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 10176 10272 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five10176) (join (sound five10180) (sound five10184))) (join (sound five10188) (join (sound five10192) (sound five10196)))) (join (join (sound five10200) (join (sound five10204) (sound five10208))) (join (sound five10212) (join (sound five10216) (sound five10220))))) (join (join (join (sound five10224) (join (sound five10228) (sound five10232))) (join (sound five10236) (join (sound five10240) (sound five10244)))) (join (join (sound five10248) (join (sound five10252) (sound five10256))) (join (sound five10260) (join (sound five10264) (sound five10268)))))) : Span (FastGram.check) 10176 10272) i lo hi
end TuranK4Minus.ShapeChecks7.B106
