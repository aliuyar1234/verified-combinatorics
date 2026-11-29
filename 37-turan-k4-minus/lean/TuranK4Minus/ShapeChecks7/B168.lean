import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B168
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five16128 : run (FastGram.check) 16128 4 = true := by decide +kernel
private theorem five16132 : run (FastGram.check) 16132 4 = true := by decide +kernel
private theorem five16136 : run (FastGram.check) 16136 4 = true := by decide +kernel
private theorem five16140 : run (FastGram.check) 16140 4 = true := by decide +kernel
private theorem five16144 : run (FastGram.check) 16144 4 = true := by decide +kernel
private theorem five16148 : run (FastGram.check) 16148 4 = true := by decide +kernel
private theorem five16152 : run (FastGram.check) 16152 4 = true := by decide +kernel
private theorem five16156 : run (FastGram.check) 16156 4 = true := by decide +kernel
private theorem five16160 : run (FastGram.check) 16160 4 = true := by decide +kernel
private theorem five16164 : run (FastGram.check) 16164 4 = true := by decide +kernel
private theorem five16168 : run (FastGram.check) 16168 4 = true := by decide +kernel
private theorem five16172 : run (FastGram.check) 16172 4 = true := by decide +kernel
private theorem five16176 : run (FastGram.check) 16176 4 = true := by decide +kernel
private theorem five16180 : run (FastGram.check) 16180 4 = true := by decide +kernel
private theorem five16184 : run (FastGram.check) 16184 4 = true := by decide +kernel
private theorem five16188 : run (FastGram.check) 16188 4 = true := by decide +kernel
private theorem five16192 : run (FastGram.check) 16192 4 = true := by decide +kernel
private theorem five16196 : run (FastGram.check) 16196 4 = true := by decide +kernel
private theorem five16200 : run (FastGram.check) 16200 4 = true := by decide +kernel
private theorem five16204 : run (FastGram.check) 16204 4 = true := by decide +kernel
private theorem five16208 : run (FastGram.check) 16208 4 = true := by decide +kernel
private theorem five16212 : run (FastGram.check) 16212 4 = true := by decide +kernel
private theorem five16216 : run (FastGram.check) 16216 4 = true := by decide +kernel
private theorem five16220 : run (FastGram.check) 16220 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 16128 16224 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five16128) (join (sound five16132) (sound five16136))) (join (sound five16140) (join (sound five16144) (sound five16148)))) (join (join (sound five16152) (join (sound five16156) (sound five16160))) (join (sound five16164) (join (sound five16168) (sound five16172))))) (join (join (join (sound five16176) (join (sound five16180) (sound five16184))) (join (sound five16188) (join (sound five16192) (sound five16196)))) (join (join (sound five16200) (join (sound five16204) (sound five16208))) (join (sound five16212) (join (sound five16216) (sound five16220)))))) : Span (FastGram.check) 16128 16224) i lo hi
end TuranK4Minus.ShapeChecks7.B168
