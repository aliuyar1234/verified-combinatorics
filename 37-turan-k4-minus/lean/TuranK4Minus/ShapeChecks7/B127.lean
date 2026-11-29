import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B127
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five12192 : run (FastGram.check) 12192 4 = true := by decide +kernel
private theorem five12196 : run (FastGram.check) 12196 4 = true := by decide +kernel
private theorem five12200 : run (FastGram.check) 12200 4 = true := by decide +kernel
private theorem five12204 : run (FastGram.check) 12204 4 = true := by decide +kernel
private theorem five12208 : run (FastGram.check) 12208 4 = true := by decide +kernel
private theorem five12212 : run (FastGram.check) 12212 4 = true := by decide +kernel
private theorem five12216 : run (FastGram.check) 12216 4 = true := by decide +kernel
private theorem five12220 : run (FastGram.check) 12220 4 = true := by decide +kernel
private theorem five12224 : run (FastGram.check) 12224 4 = true := by decide +kernel
private theorem five12228 : run (FastGram.check) 12228 4 = true := by decide +kernel
private theorem five12232 : run (FastGram.check) 12232 4 = true := by decide +kernel
private theorem five12236 : run (FastGram.check) 12236 4 = true := by decide +kernel
private theorem five12240 : run (FastGram.check) 12240 4 = true := by decide +kernel
private theorem five12244 : run (FastGram.check) 12244 4 = true := by decide +kernel
private theorem five12248 : run (FastGram.check) 12248 4 = true := by decide +kernel
private theorem five12252 : run (FastGram.check) 12252 4 = true := by decide +kernel
private theorem five12256 : run (FastGram.check) 12256 4 = true := by decide +kernel
private theorem five12260 : run (FastGram.check) 12260 4 = true := by decide +kernel
private theorem five12264 : run (FastGram.check) 12264 4 = true := by decide +kernel
private theorem five12268 : run (FastGram.check) 12268 4 = true := by decide +kernel
private theorem five12272 : run (FastGram.check) 12272 4 = true := by decide +kernel
private theorem five12276 : run (FastGram.check) 12276 4 = true := by decide +kernel
private theorem five12280 : run (FastGram.check) 12280 4 = true := by decide +kernel
private theorem five12284 : run (FastGram.check) 12284 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 12192 12288 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five12192) (join (sound five12196) (sound five12200))) (join (sound five12204) (join (sound five12208) (sound five12212)))) (join (join (sound five12216) (join (sound five12220) (sound five12224))) (join (sound five12228) (join (sound five12232) (sound five12236))))) (join (join (join (sound five12240) (join (sound five12244) (sound five12248))) (join (sound five12252) (join (sound five12256) (sound five12260)))) (join (join (sound five12264) (join (sound five12268) (sound five12272))) (join (sound five12276) (join (sound five12280) (sound five12284)))))) : Span (FastGram.check) 12192 12288) i lo hi
end TuranK4Minus.ShapeChecks7.B127
