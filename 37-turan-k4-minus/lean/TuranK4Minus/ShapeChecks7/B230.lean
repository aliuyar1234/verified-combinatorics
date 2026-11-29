import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B230
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five22080 : run (FastGram.check) 22080 4 = true := by decide +kernel
private theorem five22084 : run (FastGram.check) 22084 4 = true := by decide +kernel
private theorem five22088 : run (FastGram.check) 22088 4 = true := by decide +kernel
private theorem five22092 : run (FastGram.check) 22092 4 = true := by decide +kernel
private theorem five22096 : run (FastGram.check) 22096 4 = true := by decide +kernel
private theorem five22100 : run (FastGram.check) 22100 4 = true := by decide +kernel
private theorem five22104 : run (FastGram.check) 22104 4 = true := by decide +kernel
private theorem five22108 : run (FastGram.check) 22108 4 = true := by decide +kernel
private theorem five22112 : run (FastGram.check) 22112 4 = true := by decide +kernel
private theorem five22116 : run (FastGram.check) 22116 4 = true := by decide +kernel
private theorem five22120 : run (FastGram.check) 22120 4 = true := by decide +kernel
private theorem five22124 : run (FastGram.check) 22124 4 = true := by decide +kernel
private theorem five22128 : run (FastGram.check) 22128 4 = true := by decide +kernel
private theorem five22132 : run (FastGram.check) 22132 4 = true := by decide +kernel
private theorem five22136 : run (FastGram.check) 22136 4 = true := by decide +kernel
private theorem five22140 : run (FastGram.check) 22140 4 = true := by decide +kernel
private theorem five22144 : run (FastGram.check) 22144 4 = true := by decide +kernel
private theorem five22148 : run (FastGram.check) 22148 4 = true := by decide +kernel
private theorem five22152 : run (FastGram.check) 22152 4 = true := by decide +kernel
private theorem five22156 : run (FastGram.check) 22156 4 = true := by decide +kernel
private theorem five22160 : run (FastGram.check) 22160 4 = true := by decide +kernel
private theorem five22164 : run (FastGram.check) 22164 4 = true := by decide +kernel
private theorem five22168 : run (FastGram.check) 22168 4 = true := by decide +kernel
private theorem five22172 : run (FastGram.check) 22172 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 22080 22176 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five22080) (join (sound five22084) (sound five22088))) (join (sound five22092) (join (sound five22096) (sound five22100)))) (join (join (sound five22104) (join (sound five22108) (sound five22112))) (join (sound five22116) (join (sound five22120) (sound five22124))))) (join (join (join (sound five22128) (join (sound five22132) (sound five22136))) (join (sound five22140) (join (sound five22144) (sound five22148)))) (join (join (sound five22152) (join (sound five22156) (sound five22160))) (join (sound five22164) (join (sound five22168) (sound five22172)))))) : Span (FastGram.check) 22080 22176) i lo hi
end TuranK4Minus.ShapeChecks7.B230
