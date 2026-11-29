import TuranK4Minus.FastGram
import TuranK4Minus.CheckSpan
namespace TuranK4Minus.ShapeChecks7.B220
open Check7 CheckSpan
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem five21120 : run (FastGram.check) 21120 4 = true := by decide +kernel
private theorem five21124 : run (FastGram.check) 21124 4 = true := by decide +kernel
private theorem five21128 : run (FastGram.check) 21128 4 = true := by decide +kernel
private theorem five21132 : run (FastGram.check) 21132 4 = true := by decide +kernel
private theorem five21136 : run (FastGram.check) 21136 4 = true := by decide +kernel
private theorem five21140 : run (FastGram.check) 21140 4 = true := by decide +kernel
private theorem five21144 : run (FastGram.check) 21144 4 = true := by decide +kernel
private theorem five21148 : run (FastGram.check) 21148 4 = true := by decide +kernel
private theorem five21152 : run (FastGram.check) 21152 4 = true := by decide +kernel
private theorem five21156 : run (FastGram.check) 21156 4 = true := by decide +kernel
private theorem five21160 : run (FastGram.check) 21160 4 = true := by decide +kernel
private theorem five21164 : run (FastGram.check) 21164 4 = true := by decide +kernel
private theorem five21168 : run (FastGram.check) 21168 4 = true := by decide +kernel
private theorem five21172 : run (FastGram.check) 21172 4 = true := by decide +kernel
private theorem five21176 : run (FastGram.check) 21176 4 = true := by decide +kernel
private theorem five21180 : run (FastGram.check) 21180 4 = true := by decide +kernel
private theorem five21184 : run (FastGram.check) 21184 4 = true := by decide +kernel
private theorem five21188 : run (FastGram.check) 21188 4 = true := by decide +kernel
private theorem five21192 : run (FastGram.check) 21192 4 = true := by decide +kernel
private theorem five21196 : run (FastGram.check) 21196 4 = true := by decide +kernel
private theorem five21200 : run (FastGram.check) 21200 4 = true := by decide +kernel
private theorem five21204 : run (FastGram.check) 21204 4 = true := by decide +kernel
private theorem five21208 : run (FastGram.check) 21208 4 = true := by decide +kernel
private theorem five21212 : run (FastGram.check) 21212 4 = true := by decide +kernel
theorem five : Span (fastShapeOK .five) 21120 21216 := by
  intro i lo hi
  rw [← FastGram.check_eq]
  exact ((join (join (join (join (sound five21120) (join (sound five21124) (sound five21128))) (join (sound five21132) (join (sound five21136) (sound five21140)))) (join (join (sound five21144) (join (sound five21148) (sound five21152))) (join (sound five21156) (join (sound five21160) (sound five21164))))) (join (join (join (sound five21168) (join (sound five21172) (sound five21176))) (join (sound five21180) (join (sound five21184) (sound five21188)))) (join (join (sound five21192) (join (sound five21196) (sound five21200))) (join (sound five21204) (join (sound five21208) (sound five21212)))))) : Span (FastGram.check) 21120 21216) i lo hi
end TuranK4Minus.ShapeChecks7.B220
