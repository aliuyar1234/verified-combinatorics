import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B231
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five22176 : run (FastGram.check) 22176 4 = true := by decide +kernel
private theorem five22180 : run (FastGram.check) 22180 4 = true := by decide +kernel
private theorem five22184 : run (FastGram.check) 22184 4 = true := by decide +kernel
private theorem five22188 : run (FastGram.check) 22188 4 = true := by decide +kernel
private theorem five22192 : run (FastGram.check) 22192 4 = true := by decide +kernel
private theorem five22196 : run (FastGram.check) 22196 4 = true := by decide +kernel
private theorem five22200 : run (FastGram.check) 22200 4 = true := by decide +kernel
private theorem five22204 : run (FastGram.check) 22204 4 = true := by decide +kernel
private theorem five22208 : run (FastGram.check) 22208 4 = true := by decide +kernel
private theorem five22212 : run (FastGram.check) 22212 4 = true := by decide +kernel
private theorem five22216 : run (FastGram.check) 22216 4 = true := by decide +kernel
private theorem five22220 : run (FastGram.check) 22220 4 = true := by decide +kernel
private theorem five22224 : run (FastGram.check) 22224 4 = true := by decide +kernel
private theorem five22228 : run (FastGram.check) 22228 4 = true := by decide +kernel
private theorem five22232 : run (FastGram.check) 22232 4 = true := by decide +kernel
private theorem five22236 : run (FastGram.check) 22236 4 = true := by decide +kernel
private theorem five22240 : run (FastGram.check) 22240 4 = true := by decide +kernel
private theorem five22244 : run (FastGram.check) 22244 4 = true := by decide +kernel
private theorem five22248 : run (FastGram.check) 22248 4 = true := by decide +kernel
private theorem five22252 : run (FastGram.check) 22252 4 = true := by decide +kernel
private theorem five22256 : run (FastGram.check) 22256 4 = true := by decide +kernel
private theorem five22260 : run (FastGram.check) 22260 4 = true := by decide +kernel
private theorem five22264 : run (FastGram.check) 22264 4 = true := by decide +kernel
private theorem five22268 : run (FastGram.check) 22268 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 22176 22272 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five22176) (join (sound five22180) (sound five22184))) (join (sound five22188) (join (sound five22192) (sound five22196)))) (join (join (sound five22200) (join (sound five22204) (sound five22208))) (join (sound five22212) (join (sound five22216) (sound five22220))))) (join (join (join (sound five22224) (join (sound five22228) (sound five22232))) (join (sound five22236) (join (sound five22240) (sound five22244)))) (join (join (sound five22248) (join (sound five22252) (sound five22256))) (join (sound five22260) (join (sound five22264) (sound five22268)))))) : Span (FastGram.check) 22176 22272) i lo hi
end TuranK4Minus.ShapeChecks7.B231
